module

public import MaximalLinearCombinations.Weil.Smooth.WeilDifferential

/-!
# The canonical divisor and the Riemann–Roch theorem

A nonzero Weil differential `ω` has a divisor `(ω)`: the largest `A` with `ω ∈ Ω(A)`
(Stichtenoth, Lemma 1.5.10).  For a canonical divisor `W = (ω)`, multiplication by `ω` is an
isomorphism `L(W - A) ≅ Ω(A)`, so `i(A) = ℓ(W - A)` (Theorem 1.5.14).  It follows that
`ℓ(W) = g` and `deg W = 2g - 2`, and that `ℓ(A) = deg A + 1 - g` whenever `deg A ≥ 2g - 1`
(Theorem 1.5.17).

Throughout, the genus is `genusOf h`, the least `γ` for which Riemann's inequality holds.
-/

@[expose] public section

namespace MaximalLinearCombinations.Weil

variable {E K : Type*} [Field E] [Field K] [Algebra E K]

/-- An effective divisor of degree at most zero is zero. -/
theorem eq_zero_of_nonneg_of_divisorDeg_nonpos (hK : IsFunctionField E K) {D : Divisor E K}
    (hD : 0 ≤ D) (hdeg : divisorDeg D ≤ 0) : D = 0 := by
  classical
  have hterm : ∀ P ∈ D.support, 0 ≤ D P * (P.deg : ℤ) := fun P _ =>
    mul_nonneg (hD P) (by positivity)
  have hsum : ∑ P ∈ D.support, D P * (P.deg : ℤ) = 0 :=
    le_antisymm hdeg (Finset.sum_nonneg hterm)
  ext P
  by_contra hP
  have hmem : P ∈ D.support := Finsupp.mem_support_iff.mpr hP
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg hterm).mp hsum P hmem
  have hdeg0 : (P.deg : ℤ) ≠ 0 := by exact_mod_cast (P.deg_pos hK).ne'
  exact hP ((mul_eq_zero.mp h0).resolve_right hdeg0)

/-- `i(A) = 0` if and only if `Ω(A) = 0`. -/
theorem weilDiffs_eq_bot_iff (hK : IsFunctionField E K) (h : ∃ γ : ℕ, RiemannBound E K γ)
    (A : Divisor E K) : weilDiffs A = ⊥ ↔ specialityIndex E K A = 0 := by
  have := finiteDimensional_weilDiffs hK h A
  rw [← finrank_weilDiffs, Submodule.finrank_eq_zero]

/-- Linearly equivalent divisors have the same index of speciality. -/
theorem specialityIndex_add_principalDivisor (hK : IsFunctionField E K)
    (h : ∃ γ : ℕ, RiemannBound E K γ) {x : K} (hx : x ≠ 0) (A : Divisor E K) :
    specialityIndex E K (A + principalDivisor x) = specialityIndex E K A := by
  have h1 := specialityIndex_eq hK h (A + principalDivisor x)
  have h2 := specialityIndex_eq hK h A
  rw [ell_add_principalDivisor hK hx, divisorDeg_add, divisorDeg_principalDivisor hK hx] at h1
  omega

/-- There is a bound `c` with `i(A) = 0` whenever `deg A ≥ c` (Stichtenoth, Corollary 1.5.5). -/
theorem exists_specialityIndex_eq_zero (hK : IsFunctionField E K)
    (h : ∃ γ : ℕ, RiemannBound E K γ) :
    ∃ c : ℤ, ∀ A : Divisor E K, c ≤ divisorDeg A → specialityIndex E K A = 0 := by
  obtain ⟨D₀, hD₀⟩ := exists_ell_eq_genusOf hK h
  refine ⟨divisorDeg D₀ + genusOf h, fun A hA => ?_⟩
  -- `ℓ(A - D₀) > 0`, so `A` is equivalent to a divisor `≥ D₀`
  have hR := riemannBound_genusOf h (A - D₀)
  rw [divisorDeg_sub] at hR
  have hpos : 0 < ell (A - D₀) := by omega
  have := finiteDimensional_riemannRochSpace hK (A - D₀)
  have hne : riemannRochSpace (A - D₀) ≠ ⊥ := fun hbot =>
    hpos.ne' (Submodule.finrank_eq_zero.mpr hbot)
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hle : D₀ ≤ A + principalDivisor z := by
    have := (mem_riemannRochSpace_iff_effective hK hz0).mp hz
    intro P
    have hP := this P
    simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.add_apply, Finsupp.sub_apply] at hP ⊢
    omega
  have hell := ell_eq_of_le hK h hD₀ hle
  have hi := specialityIndex_eq hK h (A + principalDivisor z)
  rw [← specialityIndex_add_principalDivisor hK h hz0]
  omega

/-! ### The divisor of a Weil differential -/

/-- `W` is the divisor of `ω`: `ω ∈ Ω(W)`, and `ω ∈ Ω(A)` implies `A ≤ W`. -/
def IsDivisorOf (ω : Module.Dual E (Adele E K)) (W : Divisor E K) : Prop :=
  ω ∈ weilDiffs W ∧ ∀ A, ω ∈ weilDiffs A → A ≤ W

/-- **The divisor of a Weil differential** (Stichtenoth, Lemma 1.5.10). -/
theorem exists_isDivisorOf (hK : IsFunctionField E K) (h : ∃ γ : ℕ, RiemannBound E K γ)
    {ω : Module.Dual E (Adele E K)} (hω0 : ω ≠ 0) {A₀ : Divisor E K} (hA₀ : ω ∈ weilDiffs A₀) :
    ∃ W, IsDivisorOf ω W := by
  classical
  obtain ⟨c, hc⟩ := exists_specialityIndex_eq_zero hK h
  -- the degrees of the divisors `A` with `ω ∈ Ω(A)` are bounded by `c`
  have hbound : ∀ A, ω ∈ weilDiffs A → divisorDeg A < c := by
    intro A hA
    by_contra hcA
    have := (weilDiffs_eq_bot_iff hK h A).mpr (hc A (not_lt.mp hcA))
    rw [this, Submodule.mem_bot] at hA
    exact hω0 hA
  set S : Set ℤ := divisorDeg '' {A | ω ∈ weilDiffs A}
  obtain ⟨m, ⟨W, hW, rfl⟩, hmax⟩ := Int.exists_greatest_of_bdd (P := (· ∈ S))
    ⟨c, by rintro _ ⟨A, hA, rfl⟩; exact (hbound A hA).le⟩ ⟨divisorDeg A₀, A₀, hA₀, rfl⟩
  refine ⟨W, hW, fun A hA => ?_⟩
  have hsup : ω ∈ weilDiffs (W ⊔ A) := by
    rw [weilDiffs_sup]
    exact ⟨hW, hA⟩
  have hle := hmax _ ⟨_, hsup, rfl⟩
  have hnn : 0 ≤ W ⊔ A - W := sub_nonneg.mpr le_sup_left
  have h0 := eq_zero_of_nonneg_of_divisorDeg_nonpos hK hnn (by rw [divisorDeg_sub]; omega)
  rw [sub_eq_zero] at h0
  rw [← h0]
  exact le_sup_right

/-- The divisor of `x ω` is `(x) + (ω)`. -/
theorem IsDivisorOf.diffMul (hK : IsFunctionField E K) {ω : Module.Dual E (Adele E K)}
    {W : Divisor E K} (hW : IsDivisorOf ω W) {x : K} (hx : x ≠ 0) :
    IsDivisorOf (diffMul hK x ω) (W + principalDivisor x) := by
  refine ⟨diffMul_mem_weilDiffs hK hx hW.1, fun A hA => ?_⟩
  have h1 := diffMul_mem_weilDiffs hK (inv_ne_zero hx) hA
  rw [diffMul_inv_diffMul hK hx, principalDivisor_inv hK hx] at h1
  have h2 := hW.2 _ h1
  intro P
  have hP := h2 P
  simp only [Finsupp.add_apply, Finsupp.neg_apply] at hP ⊢
  omega

/-- A nonzero Weil differential exists: `Ω(-2P) ≠ 0`, since `i(-2P) ≥ 2 deg P - 1 > 0`. -/
theorem exists_weilDiff_ne_zero (hK : IsFunctionField E K) (h : ∃ γ : ℕ, RiemannBound E K γ) :
    ∃ (ω : Module.Dual E (Adele E K)) (A : Divisor E K), ω ≠ 0 ∧ ω ∈ weilDiffs A := by
  obtain ⟨P⟩ := nonempty_place hK
  set A : Divisor E K := Finsupp.single P (-2)
  have hi := specialityIndex_eq hK h A
  have hdeg : divisorDeg A = -2 * P.deg := divisorDeg_single P (-2)
  have hPdeg : (1 : ℤ) ≤ P.deg := by exact_mod_cast P.deg_pos hK
  have hpos : 0 < specialityIndex E K A := by omega
  have hne : weilDiffs A ≠ ⊥ := fun hbot =>
    absurd ((weilDiffs_eq_bot_iff hK h A).mp hbot) hpos.ne'
  obtain ⟨ω, hω, hω0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact ⟨ω, A, hω0, hω⟩

/-- A canonical divisor: the divisor of a nonzero Weil differential. -/
theorem exists_isDivisorOf_ne_zero (hK : IsFunctionField E K)
    (h : ∃ γ : ℕ, RiemannBound E K γ) :
    ∃ (ω : Module.Dual E (Adele E K)) (W : Divisor E K), ω ≠ 0 ∧ IsDivisorOf ω W := by
  obtain ⟨ω, A, hω0, hω⟩ := exists_weilDiff_ne_zero hK h
  obtain ⟨W, hW⟩ := exists_isDivisorOf hK h hω0 hω
  exact ⟨ω, W, hω0, hW⟩

/-! ### Duality -/

/-- **Duality** (Stichtenoth, Theorem 1.5.14): for the divisor `W` of a nonzero Weil
differential `ω`, `y ↦ y ω` is an isomorphism `L(W - A) ≅ Ω(A)`; hence `i(A) = ℓ(W - A)`. -/
theorem specialityIndex_eq_ell_sub (hK : IsFunctionField E K) (h : ∃ γ : ℕ, RiemannBound E K γ)
    {ω : Module.Dual E (Adele E K)} {W : Divisor E K} (hω0 : ω ≠ 0) (hW : IsDivisorOf ω W)
    (A : Divisor E K) : specialityIndex E K A = ell (W - A) := by
  let ψ : riemannRochSpace (W - A) →ₗ[E] weilDiffs A :=
    LinearMap.codRestrict (weilDiffs A) ((diffMulLeft hK ω).comp (riemannRochSpace (W - A)).subtype)
      (fun y => diffMul_mem_weilDiffs_of_mem hK y.2 hW.1)
  have hinj : Function.Injective ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    by_contra hy0
    have hy0' : (y : K) ≠ 0 := fun h' => hy0 (Subtype.ext h')
    have : diffMul hK (y : K) ω = 0 := congrArg Subtype.val hy
    exact hω0 ((diffMul_eq_zero_iff hK hy0').mp this)
  have hsurj : Function.Surjective ψ := by
    rintro ⟨η, hη⟩
    by_cases hη0 : η = 0
    · exact ⟨0, by subst hη0; exact Subtype.ext (by simp)⟩
    obtain ⟨z, rfl⟩ := exists_eq_diffMul hK h hW.1 hω0 hη
    have hz0 : z ≠ 0 := by
      rintro rfl
      exact hη0 (diffMul_zero hK ω)
    have hle := (hW.diffMul hK hz0).2 A hη
    have hz : z ∈ riemannRochSpace (W - A) := by
      rw [mem_riemannRochSpace_iff_effective hK hz0]
      intro P
      have hP := hle P
      simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.add_apply, Finsupp.sub_apply] at hP ⊢
      omega
    exact ⟨⟨z, hz⟩, rfl⟩
  rw [← finrank_weilDiffs]
  exact (LinearEquiv.ofBijective ψ ⟨hinj, hsurj⟩).finrank_eq.symm

/-- `ℓ(W) = g` for a canonical divisor `W`. -/
theorem ell_canonical (hK : IsFunctionField E K) (h : ∃ γ : ℕ, RiemannBound E K γ)
    {ω : Module.Dual E (Adele E K)} {W : Divisor E K} (hω0 : ω ≠ 0) (hW : IsDivisorOf ω W) :
    ell W = genusOf h := by
  have h1 := specialityIndex_eq_ell_sub hK h hω0 hW 0
  have h2 := specialityIndex_eq hK h 0
  rw [sub_zero] at h1
  rw [h1, ell_zero hK, divisorDeg_zero] at h2
  omega

/-- `deg W = 2g - 2` for a canonical divisor `W` (Stichtenoth, Corollary 1.5.16). -/
theorem divisorDeg_canonical (hK : IsFunctionField E K) (h : ∃ γ : ℕ, RiemannBound E K γ)
    {ω : Module.Dual E (Adele E K)} {W : Divisor E K} (hω0 : ω ≠ 0) (hW : IsDivisorOf ω W) :
    divisorDeg W = 2 * genusOf h - 2 := by
  have h1 := specialityIndex_eq_ell_sub hK h hω0 hW W
  have h2 := specialityIndex_eq hK h W
  rw [sub_self, ell_zero hK] at h1
  rw [h1, ell_canonical hK h hω0 hW] at h2
  push_cast at h2
  omega

/-- **The Riemann–Roch theorem** (Stichtenoth, Theorem 1.5.15): there is a divisor `W` of
degree `2g - 2` with `ℓ(W) = g` and `ℓ(A) - ℓ(W - A) = deg A + 1 - g` for every `A`. -/
theorem riemannRoch (hK : IsFunctionField E K) (h : ∃ γ : ℕ, RiemannBound E K γ) :
    ∃ W : Divisor E K, divisorDeg W = 2 * genusOf h - 2 ∧ ell W = genusOf h ∧
      ∀ A : Divisor E K, (ell A : ℤ) - ell (W - A) = divisorDeg A + 1 - genusOf h := by
  obtain ⟨ω, W, hω0, hW⟩ := exists_isDivisorOf_ne_zero hK h
  refine ⟨W, divisorDeg_canonical hK h hω0 hW, ell_canonical hK h hω0 hW, fun A => ?_⟩
  rw [← specialityIndex_eq_ell_sub hK h hω0 hW A]
  exact (riemannRoch_index hK h A).2

/-- `ℓ(A) = deg A + 1 - g` whenever `deg A ≥ 2g - 1` (Stichtenoth, Theorem 1.5.17). -/
theorem ell_eq_of_two_mul_genusOf_sub_one_le (hK : IsFunctionField E K)
    (h : ∃ γ : ℕ, RiemannBound E K γ) {A : Divisor E K}
    (hA : 2 * (genusOf h : ℤ) - 1 ≤ divisorDeg A) :
    (ell A : ℤ) = divisorDeg A + 1 - genusOf h := by
  obtain ⟨W, hWdeg, -, hRR⟩ := riemannRoch hK h
  have h0 : ell (W - A) = 0 := by
    apply ell_eq_zero_of_deg_neg hK
    rw [divisorDeg_sub, hWdeg]
    omega
  have := hRR A
  rw [h0] at this
  push_cast at this
  omega

end MaximalLinearCombinations.Weil
