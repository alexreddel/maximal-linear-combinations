module

public import MaximalLinearCombinations.Weil.Singular.AffineVanishing
public import MaximalLinearCombinations.Weil.Smooth.VanishingBound
public import Mathlib.Algebra.Polynomial.Basis
public import Mathlib.RingTheory.AlgebraTower

/-!
# Riemann's inequality from a bounded basis

A basis over a rational subfield gives independent polynomial multiples in
large Riemann–Roch spaces. If the basis has poles bounded by a fixed
multiple of the coordinate's pole divisor, their count gives Riemann's
inequality with a uniform constant.
-/

@[expose] public section

open IntermediateField

namespace MaximalLinearCombinations.Weil

variable {E K : Type*} [Field E] [Field K] [Algebra E K]

private theorem ell_pole_multiples_ge (hK : IsFunctionField E K) {x : K}
    (hx : Transcendental E x) {ι : Type*} [Fintype ι] (b : Module.Basis ι E⟮x⟯ K)
    (s : ℕ) (hb : ∀ i, b i ∈ riemannRochSpace (s • poleDivisor (E := E) x)) (n : ℕ) :
    (n + 1) * Fintype.card ι ≤ ell ((n + s) • poleDivisor (E := E) x) := by
  classical
  let X : E⟮x⟯ := ⟨x, mem_adjoin_simple_self E x⟩
  have hX : Transcendental E X :=
    (transcendental_algebraMap_iff (algebraMap E⟮x⟯ K).injective).mp hx
  have hpow : LinearIndependent E (fun j : Fin (n + 1) => X ^ (j : ℕ)) := by
    have h := (Polynomial.basisMonomials E).linearIndependent.map'
      (Polynomial.aeval X).toLinearMap
      (LinearMap.ker_eq_bot.mpr (transcendental_iff_injective.mp hX))
    simpa only [Function.comp_def, Polynomial.coe_basisMonomials, AlgHom.toLinearMap_apply,
      Polynomial.aeval_monomial, map_one, one_mul] using h.comp Fin.val Fin.val_injective
  let z (j : Fin (n + 1) × ι) := x ^ (j.1 : ℕ) * b j.2
  have hz : LinearIndependent E z := by
    simpa [z, X, Algebra.smul_def] using linearIndependent_smul hpow b.linearIndependent
  let D := (n + s) • poleDivisor (E := E) x
  have hzD (j : Fin (n + 1) × ι) : z j ∈ riemannRochSpace D := by
    rw [mem_riemannRochSpace]
    intro Q
    have hxQ := v_le_exp_poleDivisor hK x Q
    have hbQ := mem_riemannRochSpace.mp (hb j.2) Q
    rw [Finsupp.nsmul_apply, WithZero.exp_nsmul] at hbQ
    dsimp only [z, D]
    rw [map_mul, map_pow, Finsupp.nsmul_apply, WithZero.exp_nsmul]
    calc
      _ ≤ WithZero.exp (poleDivisor x Q) ^ (j.1 : ℕ) * WithZero.exp (poleDivisor x Q) ^ s :=
        mul_le_mul' (pow_le_pow_left' hxQ _) hbQ
      _ = WithZero.exp (poleDivisor x Q) ^ ((j.1 : ℕ) + s) := (pow_add _ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ (one_le_exp_poleDivisor hK x Q)
        (Nat.add_le_add_right (Nat.le_of_lt_succ j.1.isLt) s)
  let zD (j : Fin (n + 1) × ι) : riemannRochSpace D := ⟨z j, hzD j⟩
  have hLI : LinearIndependent E zD :=
    LinearIndependent.of_comp (riemannRochSpace D).subtype hz
  let _ := finiteDimensional_riemannRochSpace hK D
  simpa [Fintype.card_prod, ell, D] using hLI.fintype_card_le_finrank

/-- A basis over `E(x)` whose poles are bounded by `s` times the poles of the
coordinate gives Riemann's inequality with constant `s * [K : E(x)] + 1`. -/
theorem riemannInequality_of_pole_basis (hK : IsFunctionField E K) {x : K}
    (hx : Transcendental E x) {ι : Type*} [Fintype ι] (b : Module.Basis ι E⟮x⟯ K)
    (s : ℕ) (hb : ∀ i, b i ∈ riemannRochSpace (s • poleDivisor (E := E) x))
    (D : Divisor E K) :
    divisorDeg D + 1 - ((s * Fintype.card ι + 1 : ℕ) : ℤ) ≤ (ell D : ℤ) := by
  refine riemannInequality_of_pole_multiples hx (poleDivisor x)
    (poleDivisor_nonneg hK x) ?_ (fun Q => Q.finiteDimensional_residue hK) ?_
    (n₀ := s) ?_ D
  · intro Q hQ
    simpa [hQ] using v_le_exp_poleDivisor hK x Q
  · intro t ht
    refine ⟨-principalDivisor t, by simp [divisorDeg_neg, divisorDeg_principalDivisor hK ht],
      fun Q => ?_⟩
    rw [Q.v_eq_exp_ord ht, Finsupp.neg_apply, principalDivisor, Finsupp.sub_apply,
      zeroDivisor_apply hK ht, poleDivisor_apply hK]
    split_ifs with h
    · have ho : Q.ord t < 0 := not_le.mp fun h' => h.not_ge ((Q.v_le_one_iff ht).mpr h')
      simp [max_eq_left ho.le]
    · have ho := (Q.v_le_one_iff ht).mp (le_of_not_gt h)
      simp [max_eq_right ho]
  · intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    refine ⟨finiteDimensional_riemannRochSpace hK _, ?_⟩
    have hdeg : divisorDeg (poleDivisor (E := E) x) = Fintype.card ι := by
      rw [divisorDeg_poleDivisor_eq hK hx, Module.finrank_eq_card_basis b]
    have hdim : (((k + 1) * Fintype.card ι : ℕ) : ℤ) ≤
        (ell ((k + s) • poleDivisor (E := E) x) : ℤ) := by
      exact_mod_cast ell_pole_multiples_ge hK hx b s hb k
    rw [divisorDeg_nsmul, hdeg]
    push_cast at hdim ⊢
    linarith [show (0 : ℤ) ≤ Fintype.card ι by positivity]

private theorem exists_scale_mem_pole_multiples (hK : IsFunctionField E K) {x : K}
    (hx : Transcendental E x) {ι : Type*} [Finite ι] (b : ι → K) :
    ∃ t : K, t ≠ 0 ∧ ∃ s : ℕ, ∀ i,
      t * b i ∈ riemannRochSpace (s • poleDivisor (E := E) x) := by
  classical
  let _ := Fintype.ofFinite ι
  let H := poleDivisor (E := E) x
  let A : Divisor E K := ∑ i, poleDivisor (b i)
  have hA : 0 ≤ A := Finset.sum_nonneg fun i _ => poleDivisor_nonneg hK (b i)
  obtain ⟨t, ht0, ht⟩ := exists_function_for_affine_vanishing hx A H
    (fun Q hQ => by simpa [H, hQ] using v_le_exp_poleDivisor hK x Q)
    (fun Q => Q.finiteDimensional_residue hK)
  let B := A + poleDivisor (E := E) t
  let s := B.support.sup fun Q => (B Q).toNat
  have hle (Q : Place E K) : B Q ≤ (s : ℤ) := by
    by_cases hQ : Q ∈ B.support
    · have : (B Q).toNat ≤ s := Finset.le_sup (f := fun Q => (B Q).toNat) hQ
      omega
    · rw [Finsupp.notMem_support_iff.mp hQ]
      positivity
  refine ⟨t, ht0, s, fun i => ?_⟩
  rw [mem_riemannRochSpace]
  intro Q
  have hbi : poleDivisor (b i) Q ≤ A Q := by
    rw [Finsupp.finsetSum_apply]
    exact Finset.single_le_sum (fun j _ => poleDivisor_nonneg hK (b j) Q) (Finset.mem_univ i)
  have hvb : Q.v (b i) ≤ WithZero.exp (A Q) :=
    (v_le_exp_poleDivisor hK (b i) Q).trans (WithZero.exp_le_exp.mpr hbi)
  rw [map_mul, Finsupp.nsmul_apply, nsmul_eq_mul]
  change Q.v t * Q.v (b i) ≤ WithZero.exp ((s : ℤ) * H Q)
  by_cases hQ : H Q = 0
  · rw [hQ, mul_zero, WithZero.exp_zero]
    have htQ : Q.v t ≤ WithZero.exp (-(A Q)) := by
      simpa only [Int.toNat_of_nonneg (hA Q)] using ht Q hQ
    simpa only [← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero]
      using mul_le_mul' htQ hvb
  · have hH1 : (1 : ℤ) ≤ H Q := by
      have hH0 : 0 ≤ H Q := poleDivisor_nonneg hK x Q
      omega
    have hsQ : (s : ℤ) ≤ (s : ℤ) * H Q := le_mul_of_one_le_right (Int.natCast_nonneg s) hH1
    calc
      _ ≤ WithZero.exp (poleDivisor t Q) * WithZero.exp (A Q) :=
        mul_le_mul' (v_le_exp_poleDivisor hK t Q) hvb
      _ = WithZero.exp (B Q) := by
        rw [← WithZero.exp_add, add_comm]
        rfl
      _ ≤ _ := WithZero.exp_le_exp.mpr ((hle Q).trans hsQ)

/-- Every function field admits a constant in Riemann's inequality. -/
theorem IsFunctionField.exists_riemannInequality (hK : IsFunctionField E K) :
    ∃ γ : ℕ, ∀ D : Divisor E K, divisorDeg D + 1 - (γ : ℤ) ≤ (ell D : ℤ) := by
  obtain ⟨x, hx, hfin⟩ := hK.exists_transcendental
  let b := Module.finBasis E⟮x⟯ K
  obtain ⟨t, ht0, s, hs⟩ := exists_scale_mem_pole_multiples hK hx b
  let m : K ≃ₗ[E⟮x⟯] K := LinearEquiv.ofBijective (LinearMap.mul E⟮x⟯ K t) ⟨
    fun u v huv => mul_left_cancel₀ ht0 huv,
    fun y => ⟨t⁻¹ * y, by change t * (t⁻¹ * y) = y; rw [← mul_assoc, mul_inv_cancel₀ ht0, one_mul]⟩⟩
  refine ⟨s * Fintype.card _ + 1, fun D =>
    riemannInequality_of_pole_basis hK hx (b.map m) s hs D⟩

end MaximalLinearCombinations.Weil
