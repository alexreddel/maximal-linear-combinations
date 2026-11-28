module

public import MaximalLinearCombinations.Weil.Smooth.AdeleMul
public import MaximalLinearCombinations.Weil.Smooth.RiemannRochIndex
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Weil differentials

For a divisor `A`, `Ω(A)` is the space of `E`-linear forms on the repartitions that vanish on
`𝔸(A) + K` (Stichtenoth, Definition 1.5.7); a Weil differential is an element of some `Ω(A)`.
`K` acts on linear forms by `(x ω)(α) = ω(x α)`.

Main results:
* `finrank_weilDiffs`: `dim Ω(A) = i(A)` (Stichtenoth, Lemma 1.5.8);
* `diffMul_mem_weilDiffs`: `x ω ∈ Ω(A + (x))` for `ω ∈ Ω(A)` and `x ≠ 0`;
* `exists_eq_diffMul`: Weil differentials form a `K`-space of dimension at most one: if
  `ω₁ ≠ 0`, every Weil differential is `z ω₁` for some `z ∈ K` (Stichtenoth, Proposition 1.5.9).
-/

@[expose] public section

namespace MaximalLinearCombinations.Weil

variable {E K : Type*} [Field E] [Field K] [Algebra E K]

/-- `Ω(A)`: linear forms on the repartitions vanishing on `𝔸(A) + K`. -/
def weilDiffs (A : Divisor E K) : Submodule E (Module.Dual E (Adele E K)) :=
  (adelesOf A ⊔ principalAdeles E K).dualAnnihilator

theorem mem_weilDiffs {A : Divisor E K} {ω : Module.Dual E (Adele E K)} :
    ω ∈ weilDiffs A ↔ ∀ α ∈ adelesOf A ⊔ principalAdeles E K, ω α = 0 :=
  Submodule.mem_dualAnnihilator ω

theorem weilDiffs_anti {A B : Divisor E K} (h : A ≤ B) : weilDiffs B ≤ weilDiffs A :=
  Submodule.dualAnnihilator_anti (sup_le_sup_right (adelesOf_mono h) _)

/-- `Ω(A) ∩ Ω(B) = Ω(A ⊔ B)`. -/
theorem weilDiffs_sup (A B : Divisor E K) :
    weilDiffs (A ⊔ B) = weilDiffs A ⊓ weilDiffs B := by
  rw [weilDiffs, weilDiffs, weilDiffs, ← Submodule.dualAnnihilator_sup_eq, adelesOf_sup]
  congr 1
  rw [sup_sup_sup_comm, sup_idem]

/-- `dim Ω(A) = i(A)` (Stichtenoth, Lemma 1.5.8). -/
theorem finrank_weilDiffs (A : Divisor E K) :
    Module.finrank E (weilDiffs A) = specialityIndex E K A :=
  (Submodule.dualQuotEquivDualAnnihilator _).finrank_eq.symm.trans Subspace.dual_finrank_eq

theorem finiteDimensional_weilDiffs (hK : IsFunctionField E K)
    (h : ∃ γ : ℕ, RiemannBound E K γ) (A : Divisor E K) :
    FiniteDimensional E (weilDiffs A) := by
  have := (riemannRoch_index hK h A).1
  exact (Submodule.dualQuotEquivDualAnnihilator _).finiteDimensional

/-- `i(A) = ℓ(A) - deg A - 1 + g`. -/
theorem specialityIndex_eq (hK : IsFunctionField E K) (h : ∃ γ : ℕ, RiemannBound E K γ)
    (A : Divisor E K) :
    (specialityIndex E K A : ℤ) = ell A - divisorDeg A - 1 + genusOf h := by
  have := (riemannRoch_index hK h A).2
  omega

/-! ### The action of `K` -/

/-- `x ω`, the linear form `α ↦ ω (x α)`. -/
noncomputable def diffMul (hK : IsFunctionField E K) (x : K) (ω : Module.Dual E (Adele E K)) :
    Module.Dual E (Adele E K) :=
  ω ∘ₗ adeleMul hK x

theorem diffMul_apply (hK : IsFunctionField E K) (x : K) (ω : Module.Dual E (Adele E K))
    (α : Adele E K) : diffMul hK x ω α = ω (adeleMul hK x α) := rfl

/-- `x ↦ x ω`, an `E`-linear map. -/
noncomputable def diffMulLeft (hK : IsFunctionField E K) (ω : Module.Dual E (Adele E K)) :
    K →ₗ[E] Module.Dual E (Adele E K) where
  toFun x := diffMul hK x ω
  map_add' x y := by rw [diffMul, diffMul, diffMul, adeleMul_add, LinearMap.comp_add]
  map_smul' c x := by
    rw [diffMul, diffMul, adeleMul_smul, LinearMap.comp_smul, RingHom.id_apply]

theorem diffMulLeft_apply (hK : IsFunctionField E K) (ω : Module.Dual E (Adele E K)) (x : K) :
    diffMulLeft hK ω x = diffMul hK x ω := rfl

theorem diffMul_one (hK : IsFunctionField E K) (ω : Module.Dual E (Adele E K)) :
    diffMul hK 1 ω = ω := by
  rw [diffMul, adeleMul_one, LinearMap.comp_id]

theorem diffMul_zero (hK : IsFunctionField E K) (ω : Module.Dual E (Adele E K)) :
    diffMul hK 0 ω = 0 := by
  rw [diffMul, adeleMul_zero, LinearMap.comp_zero]

theorem diffMul_zero_right (hK : IsFunctionField E K) (x : K) :
    diffMul hK x (0 : Module.Dual E (Adele E K)) = 0 := rfl

theorem diffMul_mul (hK : IsFunctionField E K) (x y : K) (ω : Module.Dual E (Adele E K)) :
    diffMul hK (x * y) ω = diffMul hK y (diffMul hK x ω) := by
  rw [diffMul, diffMul, diffMul, adeleMul_mul, LinearMap.comp_assoc]

theorem diffMul_inv_diffMul (hK : IsFunctionField E K) {x : K} (hx : x ≠ 0)
    (ω : Module.Dual E (Adele E K)) : diffMul hK x⁻¹ (diffMul hK x ω) = ω := by
  rw [← diffMul_mul, mul_inv_cancel₀ hx, diffMul_one]

theorem diffMul_eq_zero_iff (hK : IsFunctionField E K) {x : K} (hx : x ≠ 0)
    {ω : Module.Dual E (Adele E K)} : diffMul hK x ω = 0 ↔ ω = 0 := by
  refine ⟨fun h0 => ?_, fun h0 => by rw [h0, diffMul_zero_right]⟩
  rw [← diffMul_inv_diffMul hK hx ω, h0, diffMul_zero_right]

/-- `x ω ∈ Ω(A + (x))` for `ω ∈ Ω(A)` and `x ≠ 0`. -/
theorem diffMul_mem_weilDiffs (hK : IsFunctionField E K) {x : K} (hx : x ≠ 0)
    {A : Divisor E K} {ω : Module.Dual E (Adele E K)} (hω : ω ∈ weilDiffs A) :
    diffMul hK x ω ∈ weilDiffs (A + principalDivisor x) := by
  rw [mem_weilDiffs] at hω ⊢
  intro α hα
  exact hω _ (map_adeleMul_le hK hx A ⟨α, hα, rfl⟩)

/-- `x ω ∈ Ω(B)` for `ω ∈ Ω(A)` and `x ∈ L(A - B)`. -/
theorem diffMul_mem_weilDiffs_of_mem (hK : IsFunctionField E K) {A B : Divisor E K} {x : K}
    (hx : x ∈ riemannRochSpace (A - B)) {ω : Module.Dual E (Adele E K)}
    (hω : ω ∈ weilDiffs A) : diffMul hK x ω ∈ weilDiffs B := by
  by_cases hx0 : x = 0
  · rw [hx0, diffMul_zero]
    exact zero_mem _
  refine weilDiffs_anti ?_ (diffMul_mem_weilDiffs hK hx0 hω)
  have := nonneg_add_principalDivisor_of_mem hK hx0 hx
  intro P
  have hP := this P
  simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.add_apply, Finsupp.sub_apply] at hP ⊢
  omega

/-! ### Weil differentials form a one-dimensional `K`-space -/

/-- **Weil differentials form a `K`-space of dimension at most one** (Stichtenoth, Proposition
1.5.9): if `ω₁ ≠ 0` and `ω₂` are Weil differentials, then `ω₂ = z ω₁` for some `z ∈ K`. -/
theorem exists_eq_diffMul (hK : IsFunctionField E K) (h : ∃ γ : ℕ, RiemannBound E K γ)
    {A₁ A₂ : Divisor E K} {ω₁ ω₂ : Module.Dual E (Adele E K)} (h₁ : ω₁ ∈ weilDiffs A₁)
    (h₁0 : ω₁ ≠ 0) (h₂ : ω₂ ∈ weilDiffs A₂) : ∃ z : K, ω₂ = diffMul hK z ω₁ := by
  by_cases h₂0 : ω₂ = 0
  · exact ⟨0, by rw [h₂0, diffMul_zero]⟩
  obtain ⟨P⟩ := nonempty_place hK
  -- a divisor `B = n P` of large degree
  set n : ℕ := (3 * (genusOf h : ℤ) + |divisorDeg A₁| + |divisorDeg A₂|).toNat + 1 with hn
  set B : Divisor E K := Finsupp.single P (n : ℤ)
  have hPdeg : (1 : ℤ) ≤ P.deg := by exact_mod_cast P.deg_pos hK
  have hdegB : divisorDeg B = n * P.deg := divisorDeg_single P n
  have hnB : (n : ℤ) ≤ n * P.deg := le_mul_of_one_le_right (by positivity) hPdeg
  have hn' : 3 * (genusOf h : ℤ) + |divisorDeg A₁| + |divisorDeg A₂| < n := by
    rw [hn]; push_cast; omega
  -- the two maps `L(Aᵢ + B) → Ω(-B)`, `y ↦ y ωᵢ`
  have hrange : ∀ {A : Divisor E K} {ω : Module.Dual E (Adele E K)}, ω ∈ weilDiffs A →
      LinearMap.range ((diffMulLeft hK ω).comp (riemannRochSpace (A + B)).subtype) ≤
        weilDiffs (-B) := by
    rintro A ω hω _ ⟨y, rfl⟩
    refine diffMul_mem_weilDiffs_of_mem hK ?_ hω
    rw [sub_neg_eq_add]
    exact y.2
  have hinj : ∀ {A : Divisor E K} {ω : Module.Dual E (Adele E K)}, ω ≠ 0 →
      Function.Injective ((diffMulLeft hK ω).comp (riemannRochSpace (A + B)).subtype) := by
    intro A ω hω0
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    by_contra hy0
    have hy0' : (y : K) ≠ 0 := fun h' => hy0 (Subtype.ext h')
    exact hω0 ((diffMul_eq_zero_iff hK hy0').mp hy)
  set U₁ := LinearMap.range ((diffMulLeft hK ω₁).comp (riemannRochSpace (A₁ + B)).subtype)
  set U₂ := LinearMap.range ((diffMulLeft hK ω₂).comp (riemannRochSpace (A₂ + B)).subtype)
  have := finiteDimensional_weilDiffs hK h (-B)
  have hU₁ : U₁ ≤ weilDiffs (-B) := hrange h₁
  have hU₂ : U₂ ≤ weilDiffs (-B) := hrange h₂
  have : FiniteDimensional E U₁ := Submodule.finiteDimensional_of_le hU₁
  have : FiniteDimensional E U₂ := Submodule.finiteDimensional_of_le hU₂
  have hrank₁ : Module.finrank E U₁ = ell (A₁ + B) := LinearMap.finrank_range_of_inj (hinj h₁0)
  have hrank₂ : Module.finrank E U₂ = ell (A₂ + B) := LinearMap.finrank_range_of_inj (hinj h₂0)
  have hsup : Module.finrank E ↥(U₁ ⊔ U₂) ≤ specialityIndex E K (-B) := by
    rw [← finrank_weilDiffs]
    exact Submodule.finrank_mono (sup_le hU₁ hU₂)
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq U₁ U₂
  -- the dimension count
  have hR₁ := riemannBound_genusOf h (A₁ + B)
  have hR₂ := riemannBound_genusOf h (A₂ + B)
  have hiB := specialityIndex_eq hK h (-B)
  have hellB : ell (-B) = 0 := by
    apply ell_eq_zero_of_deg_neg hK
    rw [divisorDeg_neg, hdegB]
    omega
  rw [divisorDeg_add, hdegB] at hR₁ hR₂
  rw [hellB, divisorDeg_neg, hdegB] at hiB
  push_cast at hiB
  have habs₁ := neg_abs_le (divisorDeg A₁)
  have habs₂ := neg_abs_le (divisorDeg A₂)
  have hpos : 0 < Module.finrank E ↥(U₁ ⊓ U₂) := by
    have : (Module.finrank E ↥(U₁ ⊔ U₂) : ℤ) + Module.finrank E ↥(U₁ ⊓ U₂) =
        ell (A₁ + B) + ell (A₂ + B) := by
      rw [← hrank₁, ← hrank₂]; exact_mod_cast hsum
    have hsup' : (Module.finrank E ↥(U₁ ⊔ U₂) : ℤ) ≤ specialityIndex E K (-B) := by
      exact_mod_cast hsup
    have : (0 : ℤ) < Module.finrank E ↥(U₁ ⊓ U₂) := by linarith
    exact_mod_cast this
  have hne : U₁ ⊓ U₂ ≠ ⊥ := fun hbot => by rw [hbot, finrank_bot] at hpos; exact hpos.false
  obtain ⟨η, hη, hη0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨⟨y₁, hy₁m⟩, hy₁⟩ := (Submodule.mem_inf.mp hη).1
  obtain ⟨⟨y₂, hy₂m⟩, hy₂⟩ := (Submodule.mem_inf.mp hη).2
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, diffMulLeft_apply] at hy₁ hy₂
  have hy₂0 : y₂ ≠ 0 := by
    rintro rfl
    rw [diffMul_zero] at hy₂
    exact hη0 hy₂.symm
  refine ⟨y₁ * y₂⁻¹, ?_⟩
  rw [diffMul_mul, hy₁, ← hy₂, diffMul_inv_diffMul hK hy₂0]

end MaximalLinearCombinations.Weil
