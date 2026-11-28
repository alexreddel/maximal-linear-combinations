module

public import MaximalLinearCombinations.Weil.Singular.RiemannTranslate
public import Mathlib.RingTheory.Polynomial.Basic

/-!
# Shifting a divisor away from the affine chart

A transcendental coordinate regular at an affine place has algebraic residue. A nonzero
polynomial in that coordinate therefore vanishes at the place. Products of these polynomials
clear the positive coefficients of a divisor on the affine chart.
-/

@[expose] public section

namespace MaximalLinearCombinations.Weil

variable {E K : Type*} [Field E] [Field K] [Algebra E K]

theorem Place.polynomial_aeval_le_one (P : Place E K) {x : K} (hx : P.v x ≤ 1)
    (g : Polynomial E) : P.v (Polynomial.aeval x g) ≤ 1 := by
  induction g using Polynomial.induction_on' with
  | add g h hg hh =>
    rw [map_add]
    exact (P.v.map_add _ _).trans (max_le hg hh)
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
      Polynomial.aeval_X, map_mul, map_pow]
    obtain rfl | ha := eq_or_ne a 0
    · simp
    rw [P.trivial_on a ha, one_mul]
    exact pow_le_one₀ zero_le hx

theorem Place.exists_polynomial_aeval_lt_one (P : Place E K) {x : K} (hx : P.v x ≤ 1)
    [FiniteDimensional E (P.valuationRing ⧸ P.maximalIdeal.comap P.valuationRing.subtype)] :
    ∃ g : Polynomial E, g ≠ 0 ∧ P.v (Polynomial.aeval x g) < 1 := by
  let e := (Polynomial.aeval x).toLinearMap.codRestrict P.valuationRing
    (P.polynomial_aeval_le_one hx)
  let f := (P.maximalIdeal.comap P.valuationRing.subtype).mkQ ∘ₗ e
  by_contra! h
  have hfin : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro g hg
    by_contra hg0
    have hl : (P.maximalIdeal.comap P.valuationRing.subtype).mkQ (e g) = 0 := hg
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hl
    exact (h g hg0).not_gt hl
  exact Polynomial.not_finite (FiniteDimensional.of_injective f hfin)

private theorem Place.pow_aeval_le_of_lt_one (P : Place E K) {x : K} {g : Polynomial E}
    (h : P.v (Polynomial.aeval x g) < 1) (n : ℕ) :
    P.v (Polynomial.aeval x g ^ n) ≤ WithZero.exp (-(n : ℤ)) := by
  have hle : P.v (Polynomial.aeval x g) ≤ WithZero.exp (-1 : ℤ) := by
    obtain hz | hz := eq_or_ne (P.v (Polynomial.aeval x g)) 0
    · simp [hz]
    · rw [← WithZero.exp_log hz, WithZero.exp_lt_one_iff] at h
      rw [← WithZero.exp_log hz, WithZero.exp_le_exp]
      omega
  rw [map_pow, show -(n : ℤ) = n • (-1 : ℤ) by simp, WithZero.exp_nsmul]
  exact pow_le_pow_left₀ zero_le hle n

/-- A nonzero polynomial function can cancel every positive coefficient of a divisor
outside the support of a fixed pole bound for a transcendental coordinate. -/
theorem exists_function_for_affine_vanishing {x : K} (hx : Transcendental E x)
    (D H : Divisor E K) (hreg : ∀ P, H P = 0 → P.v x ≤ 1)
    (hfinite : ∀ P : Place E K,
      FiniteDimensional E (P.valuationRing ⧸ P.maximalIdeal.comap P.valuationRing.subtype)) :
    ∃ t : K, t ≠ 0 ∧ ∀ P, H P = 0 → P.v t ≤ WithZero.exp (-(D P).toNat : ℤ) := by
  classical
  let T := D.support.filter fun P => H P = 0
  have hg (P : T) : ∃ g : Polynomial E, g ≠ 0 ∧ P.val.v (Polynomial.aeval x g) < 1 := by
    have := hfinite P.val
    exact P.val.exists_polynomial_aeval_lt_one (hreg _ (Finset.mem_filter.mp P.2).2)
  choose g hg0 hglt using hg
  let a (P : T) := Polynomial.aeval x (g P) ^ (D P.val).toNat
  let t := ∏ P : T, a P
  have hta (P : T) : a P ≠ 0 := by
    apply pow_ne_zero _ (fun h => hg0 P ?_)
    exact (transcendental_iff_injective.mp hx) (by simpa using h)
  refine ⟨t, Finset.prod_ne_zero_iff.mpr fun P _ => hta P, ?_⟩
  intro P hP
  have ha (Q : T) : P.v (a Q) ≤ 1 := by
    dsimp [a]
    rw [map_pow]
    exact pow_le_one₀ zero_le (P.polynomial_aeval_le_one (hreg P hP) _)
  change P.v (∏ Q : T, a Q) ≤ _
  rw [map_prod]
  by_cases hPT : P ∈ T
  · let i : T := ⟨P, hPT⟩
    calc
      _ ≤ P.v (a i) := by
        simpa using (Finset.prod_le_prod_of_subset_of_le_one₀
          (f := fun j : T => P.v (a j)) (Finset.singleton_subset_iff.mpr (Finset.mem_univ i))
          (fun _ _ => zero_le) (fun j _ _ => ha j))
      _ ≤ _ := P.pow_aeval_le_of_lt_one (hglt i) _
  · have hD : D P = 0 :=
      Finsupp.notMem_support_iff.mp (fun h => hPT (Finset.mem_filter.mpr ⟨h, hP⟩))
    simp only [hD, Int.toNat_zero, Nat.cast_zero, neg_zero, WithZero.exp_zero]
    exact Finset.prod_le_one₀ (fun _ _ => zero_le) (fun Q _ => ha Q)

private theorem exists_le_nsmul_of_le_zero_off (D H : Divisor E K)
    (hH : ∀ P, 0 ≤ H P) (hD : ∀ P, H P = 0 → D P ≤ 0) (n₀ : ℕ) :
    ∃ n ≥ n₀, ∀ P, D P ≤ (n • H : Divisor E K) P := by
  let n := max n₀ (D.support.sup fun P => (D P).toNat)
  refine ⟨n, le_max_left _ _, fun P => ?_⟩
  rw [Finsupp.nsmul_apply, nsmul_eq_mul]
  by_cases hp : 0 < D P
  · have hP : P ∈ D.support := Finsupp.mem_support_iff.mpr hp.ne'
    have hmax : (D P).toNat ≤ n :=
      (Finset.le_sup (f := fun Q => (D Q).toNat) hP).trans (le_max_right _ _)
    have hle : D P ≤ (n : ℤ) := by omega
    have hHpos : 1 ≤ H P := by
      by_contra! h
      have hzero : H P = 0 := by have := hH P; omega
      exact hp.not_ge (hD P hzero)
    exact hle.trans (by simpa using mul_le_mul_of_nonneg_left hHpos (Int.natCast_nonneg n))
  · exact (le_of_not_gt hp).trans (mul_nonneg (Int.natCast_nonneg n) (hH P))

/-- A Riemann inequality for all sufficiently large multiples of a pole divisor gives
the same inequality for every divisor. -/
theorem riemannInequality_of_pole_multiples {x : K} (hx : Transcendental E x)
    (H : Divisor E K) (hH : ∀ P, 0 ≤ H P) (hreg : ∀ P, H P = 0 → P.v x ≤ 1)
    (hfinite : ∀ P : Place E K,
      FiniteDimensional E (P.valuationRing ⧸ P.maximalIdeal.comap P.valuationRing.subtype))
    (hprincipal : ∀ t : K, t ≠ 0 → ∃ A : Divisor E K, divisorDeg A = 0 ∧
      ∀ P, P.v t = WithZero.exp (A P))
    {γ n₀ : ℕ} (hlarge : ∀ n ≥ n₀,
      FiniteDimensional E (riemannRochSpace (n • H)) ∧
        divisorDeg (n • H) + 1 - (γ : ℤ) ≤ (ell (n • H) : ℤ)) (D : Divisor E K) :
    divisorDeg D + 1 - (γ : ℤ) ≤ (ell D : ℤ) := by
  obtain ⟨t, ht0, ht⟩ := exists_function_for_affine_vanishing hx D H hreg hfinite
  obtain ⟨A, hAdeg, hA⟩ := hprincipal t ht0
  obtain ⟨n, hn, hle⟩ := exists_le_nsmul_of_le_zero_off (D + A) H hH (fun P hP => by
    have htP := ht P hP
    rw [hA P, WithZero.exp_le_exp] at htP
    rw [Finsupp.add_apply]
    omega) n₀
  obtain ⟨hfin, hdim⟩ := hlarge n hn
  exact riemannInequality_of_principal_shift ht0 hA hAdeg
    (riemannInequality_of_le hle hfinite hdim)

end MaximalLinearCombinations.Weil
