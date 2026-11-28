module

public import MaximalLinearCombinations.Weil.Smooth.RiemannRochSpace
public import MaximalLinearCombinations.Weil.Smooth.PoleDivisor
public import MaximalLinearCombinations.Weil.Smooth.RelativeQuotient

/-!
# Repartitions

A repartition (adele) of `K/E` is a family `α = (α_P)` of elements of `K`, indexed by the places,
with `α_P` regular at `P` for all but finitely many `P` (Stichtenoth, Definition 1.5.1).  For a
divisor `A`, `𝔸(A)` is the space of repartitions with `ord_P α_P ≥ -A(P)` for every `P`, and the
principal repartitions are the constant families.

The main result of this file is the local dimension count: for `A ≤ B`,
`dim 𝔸(B) / 𝔸(A) = deg B - deg A` (Stichtenoth, Lemma 1.5.2 (c)).
-/

@[expose] public section

namespace MaximalLinearCombinations.Weil

variable {E K : Type*} [Field E] [Field K] [Algebra E K]

variable (E K) in
/-- Repartitions: families of elements of `K` with finitely many poles. -/
def repartitions : Submodule E (Place E K → K) where
  carrier := {α | {P : Place E K | 1 < P.v (α P)}.Finite}
  add_mem' {α β} ha hb := by
    refine (ha.union hb).subset fun P hP => ?_
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at h hP
    exact absurd ((P.v.map_add _ _).trans (max_le h.1 h.2)) (not_le.mpr hP)
  zero_mem' := by simp
  smul_mem' c α ha := by
    refine ha.subset fun P hP => ?_
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, Algebra.smul_def, map_mul] at hP ⊢
    exact hP.trans_le (mul_le_of_le_one_left' (P.v_algebraMap_le_one c))

variable (E K) in
/-- The space of repartitions. -/
abbrev Adele := ↥(repartitions E K)

theorem mem_repartitions_of_le (A : Divisor E K) {α : Place E K → K}
    (h : ∀ P, P.v (α P) ≤ WithZero.exp (A P)) : α ∈ repartitions E K := by
  refine A.support.finite_toSet.subset fun P hP => ?_
  simp only [Set.mem_ofPred_eq] at hP
  rw [Finset.mem_coe, Finsupp.mem_support_iff]
  intro hA
  have := (h P).trans_lt' hP
  rw [hA, WithZero.exp_zero] at this
  exact lt_irrefl _ this

/-- `𝔸(A)`: repartitions with `ord_P α_P ≥ -A(P)` for every place `P`. -/
def adelesOf (A : Divisor E K) : Submodule E (Adele E K) where
  carrier := {α | ∀ P, P.v ((α : Place E K → K) P) ≤ WithZero.exp (A P)}
  add_mem' {α β} ha hb P := (P.v.map_add _ _).trans (max_le (ha P) (hb P))
  zero_mem' P := by simp
  smul_mem' c α ha P := by
    simp only [Submodule.coe_smul, Pi.smul_apply, Algebra.smul_def, map_mul]
    exact (mul_le_of_le_one_left' (P.v_algebraMap_le_one c)).trans (ha P)

theorem mem_adelesOf {A : Divisor E K} {α : Adele E K} :
    α ∈ adelesOf A ↔ ∀ P, P.v ((α : Place E K → K) P) ≤ WithZero.exp (A P) := Iff.rfl

theorem adelesOf_mono {A B : Divisor E K} (h : A ≤ B) : adelesOf A ≤ adelesOf B :=
  fun _ hα P => (hα P).trans (WithZero.exp_le_exp.mpr (h P))

variable (E K) in
/-- The principal repartitions: constant families. -/
def principalAdeles : Submodule E (Adele E K) where
  carrier := {α | ∃ x : K, ∀ P, (α : Place E K → K) P = x}
  add_mem' {α β} := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    exact ⟨x + y, fun P => by simp [hx P, hy P]⟩
  zero_mem' := ⟨0, fun P => rfl⟩
  smul_mem' c α := by
    rintro ⟨x, hx⟩
    exact ⟨c • x, fun P => by simp [hx P]⟩

/-- The constant repartition of an element (it has finitely many poles). -/
def diagonalAdele (hK : IsFunctionField E K) (x : K) : Adele E K :=
  ⟨fun _ => x, finite_poles hK x⟩

theorem diagonalAdele_mem_principalAdeles (hK : IsFunctionField E K) (x : K) :
    diagonalAdele hK x ∈ principalAdeles E K := ⟨x, fun _ => rfl⟩

theorem diagonalAdele_mem_adelesOf_iff (hK : IsFunctionField E K) (x : K) (A : Divisor E K) :
    diagonalAdele hK x ∈ adelesOf A ↔ x ∈ riemannRochSpace A := by
  rw [mem_adelesOf, mem_riemannRochSpace]
  rfl

/-- `𝔸(A + P) / 𝔸(A)` is isomorphic to the residue field of `P`, so its dimension is `deg P`
(Stichtenoth, Lemma 1.5.2). -/
theorem finrank_relQuot_adelesOf_single (hK : IsFunctionField E K) (A : Divisor E K)
    (P : Place E K) :
    FiniteDimensional E (RelQuot (adelesOf A) (adelesOf (A + Finsupp.single P 1))) ∧
      Module.finrank E (RelQuot (adelesOf A) (adelesOf (A + Finsupp.single P 1))) = P.deg := by
  classical
  set B := A + Finsupp.single P 1 with hB
  have hBP : B P = A P + 1 := by simp [hB]
  have hBQ : ∀ Q, Q ≠ P → B Q = A Q := fun Q hQ => by simp [hB, Ne.symm hQ]
  obtain ⟨t, ht0, ht⟩ := P.exists_ord_eq_one
  set n := B P
  have hPt : P.v (t ^ n) = WithZero.exp (-n) := by
    rw [P.v_eq_exp_ord (zpow_ne_zero _ ht0), P.ord_zpow, ht, mul_one]
  have hPtinv : P.v (t ^ (-n)) = WithZero.exp n := by
    rw [P.v_eq_exp_ord (zpow_ne_zero _ ht0), P.ord_zpow, ht, mul_one, neg_neg]
  -- the map `α ↦ (t ^ n α_P mod m_P)`
  have hmul : ∀ α : adelesOf B, t ^ n * ((α : Adele E K) : Place E K → K) P ∈ P.valuationRing := by
    intro α
    rw [Place.mem_valuationRing, map_mul, hPt]
    calc WithZero.exp (-n) * P.v (((α : Adele E K) : Place E K → K) P) ≤
          WithZero.exp (-n) * WithZero.exp n := mul_le_mul_right (α.2 P) _
      _ = 1 := by rw [← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero]
  let ev : adelesOf B →ₗ[E] K :=
    (LinearMap.mulLeft E (t ^ n)).comp ((LinearMap.proj P).comp
      ((repartitions E K).subtype.comp (adelesOf B).subtype))
  let φ : adelesOf B →ₗ[E] P.Residue :=
    (Submodule.mkQ _).comp (LinearMap.codRestrict P.valuationRing ev hmul)
  have hφ : ∀ α : adelesOf B, φ α = Submodule.Quotient.mk
      ⟨t ^ n * ((α : Adele E K) : Place E K → K) P, hmul α⟩ := fun α => rfl
  have hsurj : Function.Surjective φ := by
    intro r
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ r
    set f : Place E K → K := Pi.single P (t ^ (-n) * (y : K)) with hf
    have hfle : ∀ Q, Q.v (f Q) ≤ WithZero.exp (B Q) := by
      intro Q
      by_cases hQ : Q = P
      · subst hQ
        rw [hf, Pi.single_eq_same, map_mul, hPtinv]
        calc WithZero.exp n * Q.v (y : K) ≤ WithZero.exp n * 1 := mul_le_mul_right y.2 _
          _ = WithZero.exp (B Q) := by rw [mul_one]
      · rw [hf, Pi.single_eq_of_ne hQ, map_zero]
        exact zero_le
    refine ⟨⟨⟨f, mem_repartitions_of_le B hfle⟩, hfle⟩, ?_⟩
    rw [hφ]
    congr 1
    apply Subtype.ext
    change t ^ n * f P = (y : K)
    rw [hf, Pi.single_eq_same, ← mul_assoc, ← zpow_add₀ ht0, add_neg_cancel, zpow_zero, one_mul]
  -- the kernel is `𝔸(A)`
  have hker : LinearMap.ker φ = (adelesOf A).comap (adelesOf B).subtype := by
    ext α
    rw [LinearMap.mem_ker, hφ, Place.residue_mk_eq_zero, Submodule.mem_comap,
      Submodule.subtype_apply, mem_adelesOf]
    change P.v (t ^ n * ((α : Adele E K) : Place E K → K) P) < 1 ↔ _
    rw [map_mul, hPt]
    constructor
    · intro h Q
      by_cases hQ : Q = P
      · subst hQ
        have h1 : Q.v (((α : Adele E K) : Place E K → K) Q) < WithZero.exp n := by
          have h2 := mul_lt_mul_of_pos_left h (zero_lt_iff.mpr (WithZero.exp_ne_zero (a := n)))
          rwa [← mul_assoc, ← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero, one_mul,
            mul_one] at h2
        rw [hBP] at h1
        induction hv : Q.v (((α : Adele E K) : Place E K → K) Q) using WithZero.expRecOn with
        | zero => exact zero_le
        | exp k =>
          rw [hv, WithZero.exp_lt_exp] at h1
          rw [WithZero.exp_le_exp]
          omega
      · rw [← hBQ Q hQ]
        exact α.2 Q
    · intro h
      calc WithZero.exp (-n) * P.v (((α : Adele E K) : Place E K → K) P) ≤
            WithZero.exp (-n) * WithZero.exp (A P) := mul_le_mul_right (h P) _
        _ < 1 := by
            rw [← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_lt_exp]
            omega
  have hres := P.finiteDimensional_residue hK
  let e : RelQuot (adelesOf A) (adelesOf B) ≃ₗ[E] P.Residue :=
    (Submodule.quotEquivOfEq _ _ hker.symm).trans (φ.quotKerEquivOfSurjective hsurj)
  exact ⟨e.symm.finiteDimensional, e.finrank_eq⟩

/-- `dim 𝔸(A + D) / 𝔸(A) = deg D` for effective `D` (Stichtenoth, Lemma 1.5.2 (c)). -/
theorem finrank_relQuot_adelesOf_add (hK : IsFunctionField E K) (A : Divisor E K)
    {D : Divisor E K} (hD : 0 ≤ D) :
    FiniteDimensional E (RelQuot (adelesOf A) (adelesOf (A + D))) ∧
      (Module.finrank E (RelQuot (adelesOf A) (adelesOf (A + D))) : ℤ) = divisorDeg D := by
  classical
  -- induction on `deg D`, removing one place at a time
  obtain ⟨N, hN⟩ : ∃ N : ℕ, divisorDeg D = N :=
    ⟨(divisorDeg D).toNat, (Int.toNat_of_nonneg (divisorDeg_nonneg hD)).symm⟩
  induction N using Nat.strong_induction_on generalizing D with
  | _ N ih =>
    by_cases hD0 : D = 0
    · subst hD0
      have : Subsingleton (RelQuot (adelesOf A) (adelesOf (A + 0))) := by
        rw [add_zero]
        exact Submodule.Quotient.subsingleton_iff.mpr (Submodule.comap_subtype_self _)
      exact ⟨inferInstance, by rw [Module.finrank_zero_of_subsingleton, divisorDeg_zero]; rfl⟩
    obtain ⟨P, hP⟩ : ∃ P, D P ≠ 0 := by
      by_contra! h
      exact hD0 (Finsupp.ext h)
    have hPD : Finsupp.single P 1 ≤ D := fun Q => by
      by_cases hQ : Q = P
      · subst hQ
        have := hD Q
        simp at this ⊢
        omega
      · simpa [Finsupp.single_apply, Ne.symm hQ] using hD Q
    set D' := D - Finsupp.single P 1
    have hD' : 0 ≤ D' := sub_nonneg.mpr hPD
    have hdeg : divisorDeg D = divisorDeg D' + P.deg := by
      simp [D', divisorDeg_sub, divisorDeg_single]
    have := P.deg_pos hK
    have := divisorDeg_nonneg hD'
    obtain ⟨_, hrank'⟩ := ih (N - P.deg) (by omega) hD' (by omega)
    have hAD : A + D' + Finsupp.single P 1 = A + D := by simp [D', add_assoc]
    obtain ⟨_, hrankstep⟩ := hAD ▸ finrank_relQuot_adelesOf_single hK (A + D') P
    have hle1 : adelesOf A ≤ adelesOf (A + D') := adelesOf_mono (le_add_of_nonneg_right hD')
    have hle2 : adelesOf (A + D') ≤ adelesOf (A + D) := by
      rw [← hAD]
      exact adelesOf_mono (le_add_of_nonneg_right (Finsupp.single_nonneg.mpr zero_le_one))
    have := finiteDimensional_relQuot_of_chain hle1 hle2
    obtain ⟨-, -, hsum⟩ := finrank_relQuot_chain hle1 hle2
    refine ⟨this, ?_⟩
    rw [hsum, hdeg]
    push_cast
    rw [hrankstep, hrank', add_comm]

end MaximalLinearCombinations.Weil
