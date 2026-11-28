module

public import MaximalLinearCombinations.Weil.Smooth.Adeles
public import MaximalLinearCombinations.Weil.Smooth.DivisorClass

/-!
# Multiplying repartitions by elements of `K`

A repartition multiplied componentwise by `x ∈ K` is again a repartition, since `x` has
finitely many poles.  Multiplication by `x ≠ 0` maps `𝔸(A + (x))` onto `𝔸(A)` and preserves the
principal repartitions.  We also record `𝔸(A ⊔ B) = 𝔸(A) + 𝔸(B)`.

These are the facts about repartitions used for Weil differentials (Stichtenoth, 1.5.6–1.5.11).
-/

@[expose] public section

namespace MaximalLinearCombinations.Weil

variable {E K : Type*} [Field E] [Field K] [Algebra E K]

/-- `P.v (x * y) ≤ exp n` if and only if `P.v y ≤ exp (n + ord_P x)`. -/
theorem Place.v_mul_le_exp_iff (P : Place E K) {x : K} (hx : x ≠ 0) (y : K) (n : ℤ) :
    P.v (x * y) ≤ WithZero.exp n ↔ P.v y ≤ WithZero.exp (n + P.ord x) := by
  rw [map_mul, P.v_eq_exp_ord hx, mul_comm, ← le_div_iff₀ (zero_lt_iff.mpr WithZero.exp_ne_zero),
    ← WithZero.exp_sub, sub_neg_eq_add]

/-- Componentwise multiplication of a repartition by `x ∈ K`. -/
noncomputable def adeleMul (hK : IsFunctionField E K) (x : K) : Adele E K →ₗ[E] Adele E K where
  toFun α := ⟨fun P => x * (α : Place E K → K) P, by
    refine ((finite_poles hK x).union α.2).subset fun P hP => ?_
    simp only [Set.mem_ofPred_eq, map_mul] at hP
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at h
    exact absurd (mul_le_one' h.1 h.2) (not_le.mpr hP)⟩
  map_add' α β := Subtype.ext (funext fun P => mul_add _ _ _)
  map_smul' c α := Subtype.ext (funext fun P => mul_smul_comm c x _)

theorem adeleMul_apply (hK : IsFunctionField E K) (x : K) (α : Adele E K) (P : Place E K) :
    ((adeleMul hK x α : Adele E K) : Place E K → K) P = x * (α : Place E K → K) P := rfl

theorem adeleMul_one (hK : IsFunctionField E K) : adeleMul hK (1 : K) = LinearMap.id :=
  LinearMap.ext fun _ => Subtype.ext (funext fun _ => one_mul _)

theorem adeleMul_mul (hK : IsFunctionField E K) (x y : K) :
    adeleMul hK (x * y) = (adeleMul hK x).comp (adeleMul hK y) :=
  LinearMap.ext fun _ => Subtype.ext (funext fun _ => mul_assoc _ _ _)

theorem adeleMul_add (hK : IsFunctionField E K) (x y : K) :
    adeleMul hK (x + y) = adeleMul hK x + adeleMul hK y :=
  LinearMap.ext fun _ => Subtype.ext (funext fun _ => add_mul _ _ _)

theorem adeleMul_smul (hK : IsFunctionField E K) (c : E) (x : K) :
    adeleMul hK (c • x) = c • adeleMul hK x :=
  LinearMap.ext fun _ => Subtype.ext (funext fun _ => smul_mul_assoc _ _ _)

theorem adeleMul_zero (hK : IsFunctionField E K) : adeleMul hK (0 : K) = 0 :=
  LinearMap.ext fun _ => Subtype.ext (funext fun _ => zero_mul _)

/-- `x α ∈ 𝔸(A)` if and only if `α ∈ 𝔸(A + (x))`. -/
theorem adeleMul_mem_adelesOf_iff (hK : IsFunctionField E K) {x : K} (hx : x ≠ 0)
    (A : Divisor E K) (α : Adele E K) :
    adeleMul hK x α ∈ adelesOf A ↔ α ∈ adelesOf (A + principalDivisor x) := by
  simp only [mem_adelesOf, adeleMul_apply, Finsupp.add_apply, principalDivisor_apply hK hx,
    Place.v_mul_le_exp_iff _ hx]

theorem adeleMul_mem_principalAdeles (hK : IsFunctionField E K) (x : K) {α : Adele E K}
    (hα : α ∈ principalAdeles E K) : adeleMul hK x α ∈ principalAdeles E K := by
  obtain ⟨y, hy⟩ := hα
  exact ⟨x * y, fun P => by rw [adeleMul_apply, hy P]⟩

/-- Multiplication by `x ≠ 0` maps `𝔸(A + (x)) + K` into `𝔸(A) + K`. -/
theorem map_adeleMul_le (hK : IsFunctionField E K) {x : K} (hx : x ≠ 0) (A : Divisor E K) :
    (adelesOf (A + principalDivisor x) ⊔ principalAdeles E K).map (adeleMul hK x) ≤
      adelesOf A ⊔ principalAdeles E K := by
  rw [Submodule.map_sup]
  refine sup_le_sup ?_ ?_
  · rintro _ ⟨α, hα, rfl⟩
    exact (adeleMul_mem_adelesOf_iff hK hx A α).mpr hα
  · rintro _ ⟨α, hα, rfl⟩
    exact adeleMul_mem_principalAdeles hK x hα

/-- `𝔸(A ⊔ B) = 𝔸(A) + 𝔸(B)`. -/
theorem adelesOf_sup (A B : Divisor E K) :
    adelesOf (A ⊔ B) = adelesOf A ⊔ adelesOf B := by
  classical
  refine le_antisymm (fun α hα => ?_)
    (sup_le (adelesOf_mono le_sup_left) (adelesOf_mono le_sup_right))
  -- keep `α_P` where `B(P) ≤ A(P)`; the remainder lies in `𝔸(B)`
  let f : Place E K → K := fun P => if B P ≤ A P then (α : Place E K → K) P else 0
  have hfA : ∀ P, P.v (f P) ≤ WithZero.exp (A P) := fun P => by
    by_cases h : B P ≤ A P
    · simpa [f, h] using hα P
    · simp [f, h]
  let a : Adele E K := ⟨f, mem_repartitions_of_le A hfA⟩
  have hb : α - a ∈ adelesOf B := fun P => by
    by_cases h : B P ≤ A P
    · simp [a, f, h]
    · simpa [a, f, h, (not_le.mp h).le] using hα P
  simpa using Submodule.add_mem_sup (show a ∈ adelesOf A from hfA) hb

end MaximalLinearCombinations.Weil
