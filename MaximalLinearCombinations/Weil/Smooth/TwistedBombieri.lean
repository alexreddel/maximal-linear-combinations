module

public import MaximalLinearCombinations.Weil.Smooth.BombieriCount

/-!
# The twisted Bombieri estimate

Bombieri's argument works for a *twisted* Frobenius as well.  Let `T : K → K` be `E`-linear,
`Q = q₀ ^ 2` with `q₀ = p ^ e`, and call a place `P` *`T`-twisted* (relative to `L(n P₀)`) if

  `w ^ Q ≡ T w  (mod m_P)`  for every `w ∈ L(n P₀)`.

For an automorphism `σ` of `K/E` and `T = σ⁻¹` these are the places fixed by `σ` at which `σ`
acts on the residue field as the inverse of the `Q`-power Frobenius; for `T = id` and `Q = q ^ r`
they include every place whose degree divides `r`.  Places are counted with their degrees.

* `Place.v_sum_pow_mul_pow_le_of_congr`: if `yᵢ ^ Q ≡ zᵢ` at `P` and `∑ xᵢ ^ q₀ zᵢ = 0`, then
  `∑ xᵢ ^ q₀ yᵢ ^ Q` vanishes to order `≥ q₀` at `P` (any degree).
* `twisted_bombieri_count`: an auxiliary function with relation `∑ xᵢ ^ q₀ T yᵢ = 0` gives
  `q₀ ∑_{P ∈ S} deg P ≤ q₀ m + Q n` for twisted places `S` other than `P₀`.

The resulting bound on the number of twisted places is `twisted_bombieri_bound_pow`.
-/

@[expose] public section

namespace MaximalLinearCombinations.Weil

variable {E K : Type*} [Field E] [Field K] [Algebra E K]

namespace Place

variable (P : Place E K)

/-- **Vanishing under a congruence.** If `xᵢ, yᵢ` are regular at `P`, `yᵢ ^ Q ≡ zᵢ` modulo
`m_P` with `Q = p ^ (2 e)`, and `∑ xᵢ ^ q₀ zᵢ = 0` for `q₀ = p ^ e`, then
`v_P (∑ xᵢ ^ q₀ yᵢ ^ Q) ≤ exp (-q₀)`.  The place may have any degree. -/
theorem v_sum_pow_mul_pow_le_of_congr {p e Q : ℕ} [Fact p.Prime] [CharP E p]
    (hQ : Q = p ^ (2 * e)) {ι : Type*} (s : Finset ι) (x y z : ι → K)
    (hx : ∀ i ∈ s, P.v (x i) ≤ 1) (hz : ∀ i ∈ s, P.v (y i ^ Q - z i) < 1)
    (hrel : ∑ i ∈ s, x i ^ p ^ e * z i = 0) :
    P.v (∑ i ∈ s, x i ^ p ^ e * y i ^ Q) ≤ WithZero.exp (-(p ^ e : ℕ) : ℤ) := by
  have : CharP K p := charP_of_injective_algebraMap (algebraMap E K).injective p
  set f := ∑ i ∈ s, x i ^ p ^ e * y i ^ Q with hf
  have hf1 : P.v f < 1 := by
    have heq : f = ∑ i ∈ s, x i ^ p ^ e * (y i ^ Q - z i) := by
      rw [hf, ← sub_zero (∑ i ∈ s, x i ^ p ^ e * y i ^ Q), ← hrel, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [heq]
    refine P.v.map_sum_lt one_ne_zero fun i hi => ?_
    rw [map_mul, map_pow]
    exact (mul_le_of_le_one_left' (pow_le_one' (hx i hi) _)).trans_lt (hz i hi)
  set g := ∑ i ∈ s, x i * y i ^ p ^ e
  have hfg : f = g ^ p ^ e := by
    rw [sum_pow_char_pow]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pow, ← pow_mul, hQ, ← sq, ← pow_mul, mul_comm 2 e]
  have hg1 : P.v g < 1 := by
    by_contra! h
    exact hf1.not_ge (by rw [hfg, map_pow]; exact one_le_pow_of_one_le' h _)
  rw [hfg, map_pow]
  calc P.v g ^ p ^ e ≤ WithZero.exp (-1) ^ p ^ e :=
        pow_le_pow_left₀ zero_le (WithZero.le_exp_neg_one_of_lt_one hg1) _
    _ = WithZero.exp (-(p ^ e : ℕ) : ℤ) := by
        rw [← WithZero.exp_nsmul, nsmul_eq_mul, mul_neg_one]

end Place

/-- **The twisted count.** Let `xᵢ ∈ L(m P₀)`, `yᵢ ∈ L(n P₀)` with `∑ xᵢ ^ q₀ T yᵢ = 0` and
`f = ∑ xᵢ ^ q₀ yᵢ ^ Q ≠ 0`.  If every `P ∈ S` differs from `P₀` and satisfies
`w ^ Q ≡ T w (mod m_P)` for all `w ∈ L(n P₀)`, then `q₀ ∑_{P ∈ S} deg P ≤ q₀ m + Q n`. -/
theorem twisted_bombieri_count (hK : IsFunctionField E K) {p e Q : ℕ} [Fact p.Prime] [CharP E p]
    (hQ : Q = p ^ (2 * e)) {P₀ : Place E K} (hP₀ : P₀.deg = 1) (m n : ℕ) (T : K →ₗ[E] K)
    {ι : Type*} (s : Finset ι) (x y : ι → K)
    (hx : ∀ i ∈ s, x i ∈ riemannRochSpace (Finsupp.single P₀ (m : ℤ)))
    (hy : ∀ i ∈ s, y i ∈ riemannRochSpace (Finsupp.single P₀ (n : ℤ)))
    (hrel : ∑ i ∈ s, x i ^ p ^ e * T (y i) = 0) (hf0 : ∑ i ∈ s, x i ^ p ^ e * y i ^ Q ≠ 0)
    (S : Finset (Place E K))
    (hS : ∀ P ∈ S, P ≠ P₀ ∧
      ∀ w ∈ riemannRochSpace (Finsupp.single P₀ (n : ℤ)), P.v (w ^ Q - T w) < 1) :
    ((p ^ e : ℕ) : ℤ) * ∑ P ∈ S, (P.deg : ℤ) ≤ (p ^ e : ℕ) * m + Q * n := by
  set D : Divisor E K := (p ^ e) • Finsupp.single P₀ (m : ℤ) + Q • Finsupp.single P₀ (n : ℤ)
    with hDdef
  have hfD := sum_pow_mul_pow_mem_riemannRochSpace s x y (p ^ e) Q hx hy
  have hD : 0 ≤ D := add_nonneg (nsmul_nonneg (Finsupp.single_nonneg.mpr (by positivity)) _)
    (nsmul_nonneg (Finsupp.single_nonneg.mpr (by positivity)) _)
  have hm : ∀ P ∈ S, ((p ^ e : ℕ) : ℤ) ≤ P.ord (∑ i ∈ s, x i ^ p ^ e * y i ^ Q) := fun P hPS => by
    obtain ⟨hne, hcong⟩ := hS P hPS
    have h := P.v_sum_pow_mul_pow_le_of_congr hQ s x y (fun i => T (y i))
      (fun i hi => v_le_one_of_mem_riemannRochSpace_single hne (hx i hi))
      (fun i hi => hcong _ (hy i hi)) hrel
    rwa [P.v_le_exp_iff hf0, neg_neg] at h
  have h := sum_vanishing_mul_deg_le_divisorDeg hK hf0 hD hfD S (fun _ => ((p ^ e : ℕ) : ℤ)) hm
  have hdegD : divisorDeg D = (p ^ e : ℕ) * m + Q * n := by
    rw [hDdef, divisorDeg_add, divisorDeg_nsmul, divisorDeg_nsmul, divisorDeg_single,
      divisorDeg_single, hP₀]
    push_cast
    ring
  rwa [hdegD, ← Finset.mul_sum] at h

end MaximalLinearCombinations.Weil
