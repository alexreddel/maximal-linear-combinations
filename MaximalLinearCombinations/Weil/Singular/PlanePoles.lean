module

public import MaximalLinearCombinations.Weil.Singular.RiemannInequality
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Pole bounds for polynomial coordinates

If the top coefficient in one coordinate of a plane equation is a nonzero constant, that
coordinate has at most the pole order of the other coordinate at every place.
-/

@[expose] public section

open MvPolynomial

namespace MaximalLinearCombinations.Weil

variable {E K : Type*} [Field E] [Field K] [Algebra E K]

private theorem Place.map_algebraMap_le_one (P : Place E K) (a : E) :
    P.v (algebraMap E K a) ≤ 1 := by
  obtain rfl | ha := eq_or_ne a 0
  · simp
  · exact (P.trivial_on a ha).le

/-- If all the variables have value at most `B ≥ 1`, evaluating a polynomial of total
degree at most `n` gives a value at most `B ^ n`. -/
theorem Place.aeval_le_pow {σ : Type*} (P : Place E K) (x : σ → K)
    {B : WithZero (Multiplicative ℤ)} (hB : 1 ≤ B) (hx : ∀ i, P.v (x i) ≤ B) {n : ℕ}
    {F : MvPolynomial σ E} (hn : F.totalDegree ≤ n) :
    P.v (aeval x F) ≤ B ^ n := by
  classical
  rw [aeval_def, eval₂_eq]
  apply P.v.map_sum_le
  intro b hb
  rw [map_mul, map_prod]
  simp only [map_pow]
  calc
    _ ≤ 1 * ∏ i ∈ b.support, B ^ b i := by
      apply mul_le_mul_of_nonneg (P.map_algebraMap_le_one _) _ zero_le zero_le
      exact Finset.prod_le_prod₀ (fun _ _ => zero_le)
        (fun i _ => pow_le_pow_left₀ zero_le (hx i) _)
    _ = B ^ b.degree := by rw [one_mul, Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]
    _ ≤ B ^ n := pow_le_pow_right₀ hB ((le_totalDegree hb).trans hn)

/-- In an affine equation of total degree at most `m` with a nonzero coefficient of
`Y ^ m`, the pole order of `Y` is bounded by the pole order of `X`. -/
theorem Place.rightCoordinate_le_of_aeval_eq_zero (P : Place E K)
    {x y : K} {f : MvPolynomial (Fin 2) E} {m : ℕ} (hdegree : f.totalDegree ≤ m)
    (htop : f.coeff (Finsupp.single 1 m) ≠ 0) (hf : aeval ![x, y] f = 0) :
    P.v y ≤ max 1 (P.v x) := by
  classical
  by_contra! h
  let b₀ : Fin 2 →₀ ℕ := Finsupp.single 1 m
  let term (b : Fin 2 →₀ ℕ) : K := algebraMap E K (f.coeff b) * (x ^ b 0 * y ^ b 1)
  have hb₀ : b₀ ∈ f.support := mem_support_iff.mpr htop
  have hterm : P.v (term b₀) = P.v y ^ m := by
    simp [term, b₀, P.trivial_on _ htop]
  have hsum : aeval ![x, y] f = ∑ b ∈ f.support, term b := by
    rw [aeval_def, eval₂_eq']
    simp [term, Fin.prod_univ_two]
  have hy : 1 < P.v y := (le_max_left _ _).trans_lt h
  have hy0 : 0 < P.v y := zero_lt_one.trans hy
  have hdom : ∀ b ∈ f.support \ {b₀}, P.v (term b) < P.v (term b₀) := by
    intro b hb
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hb
    have hmn : b 0 + b 1 ≤ m := by
      have hd := (le_totalDegree hb.1).trans hdegree
      rw [b.sum_fintype _ (fun _ => rfl), Fin.sum_univ_two] at hd
      exact hd
    have hj : b 1 < m := by
      by_contra! hj
      have h0 : b 0 = 0 := by omega
      have h1 : b 1 = m := by omega
      apply hb.2
      ext i
      fin_cases i <;> simp [b₀, h0, h1]
    have hm : 0 < m - b 1 := by omega
    rw [hterm, show m = m - b 1 + b 1 by omega, pow_add]
    dsimp [term]
    rw [map_mul, map_mul, map_pow, map_pow,
      P.trivial_on _ (mem_support_iff.mp hb.1), one_mul]
    apply mul_lt_mul_of_pos_right _ (pow_pos hy0 _)
    calc
      (P.v x) ^ b 0 ≤ max 1 (P.v x) ^ b 0 := pow_le_pow_left₀ zero_le (le_max_right _ _) _
      _ ≤ max 1 (P.v x) ^ (m - b 1) := pow_le_pow_right₀ (le_max_left _ _) (by omega)
      _ < (P.v y) ^ (m - b 1) := pow_lt_pow_left₀ h zero_le hm.ne'
  have hval := P.v.map_sum_eq_of_lt hb₀ hdom
  rw [← hsum, hf, map_zero, hterm] at hval
  exact (pow_pos hy0 m).ne' hval.symm

end MaximalLinearCombinations.Weil
