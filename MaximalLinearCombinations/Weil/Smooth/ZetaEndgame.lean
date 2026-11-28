module

public import MaximalLinearCombinations.Weil.Smooth.PowerSums
public import MaximalLinearCombinations.Weil.Smooth.ZetaCoefficients
public import MaximalLinearCombinations.Weil.Smooth.ZetaFactorization

/-!
# The last step of the zeta-function route to the Weil bound

Suppose the numbers `N k` (in the application, the number of places of degree one of the
function field after extending the constants to `𝔽_{q^k}`) are given by
`N k = q ^ k + 1 - ∑ᵢ αᵢ ^ k` for finitely many complex numbers `αᵢ` (the reciprocal roots of the
numerator of the zeta function), and that along some arithmetic progression `k = s n` they
satisfy a two-sided estimate `|N k - (q ^ k + 1)| ≤ C √q ^ k`.  Then every `αᵢ` has absolute
value at most `√q` (`norm_le_of_power_sum_bound_on_multiples`), and so
`N 1 ≤ q + 1 + m √q`, where `m` is the number of the `αᵢ`.

`weil_of_zeta` assembles the zeta-function route in the abstract setting of
`ZetaCoefficients.lean` (a type of "places" with positive degrees, finitely many of each degree):
if `Z(t) (1 - t) (1 - q t)` is an integral polynomial of degree at most `2 g`
(`ZetaNumerator.lean`), and the counts `N_k = ∑_{d ∣ k} d B_d` satisfy the two-sided estimate
along an arithmetic progression, then the number `B_1` of places of degree one is at most
`q + 1 + 2 g √q`.

This file does not mention function fields.
-/

@[expose] public section

namespace MaximalLinearCombinations.Weil

/-- **From power sums to the Weil bound.**  If `N k = q ^ k + 1 - ∑ᵢ αᵢ ^ k` for every `k ≥ 1`,
and `|N k - (q ^ k + 1)| ≤ C √q ^ k` along the multiples `k = s n` (`n ≥ N₀`) of some `s ≠ 0`,
then `N 1 ≤ q + 1 + m √q`, where `m` is the number of the `αᵢ`. -/
theorem le_of_power_sums {ι : Type*} [Fintype ι] {q : ℝ} (hq : 0 < q) (N : ℕ → ℝ) (α : ι → ℂ)
    (hN : ∀ k, 1 ≤ k → (N k : ℂ) = (q : ℂ) ^ k + 1 - ∑ i, α i ^ k)
    {C : ℝ} {s N₀ : ℕ} (hs : s ≠ 0)
    (hbound : ∀ n ≥ N₀, |N (s * n) - (q ^ (s * n) + 1)| ≤ C * Real.sqrt q ^ (s * n)) :
    N 1 ≤ q + 1 + Fintype.card ι * Real.sqrt q := by
  -- the power sums are real: `∑ᵢ αᵢ ^ k = q ^ k + 1 - N k`
  have hsum : ∀ k, 1 ≤ k → ∑ i, α i ^ k = ((q ^ k + 1 - N k : ℝ) : ℂ) := by
    intro k hk
    have := hN k hk
    push_cast
    linear_combination this
  have hroot : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq
  have hmain : ‖∑ i, α i‖ ≤ Fintype.card ι * Real.sqrt q := by
    refine norm_power_sum_le_card_mul_of_bound_on_multiples α (C := C) (N := max N₀ 1) hroot hs ?_
    intro n hn
    have hn1 : 1 ≤ s * n :=
      Nat.one_le_iff_ne_zero.mpr (mul_ne_zero hs (by omega))
    rw [hsum _ hn1, Complex.norm_real, Real.norm_eq_abs, ← pow_mul, abs_sub_comm]
    exact hbound n (le_of_max_le_left hn)
  have h1 := hsum 1 le_rfl
  simp only [pow_one] at h1
  rw [h1, Complex.norm_real, Real.norm_eq_abs] at hmain
  have := neg_abs_le (q + 1 - N 1)
  linarith

/-- There is exactly one effective divisor of degree zero. -/
theorem effCount_zero {Pl : Type*} {deg : Pl → ℕ} (hpos : ∀ x, 0 < deg x) :
    effCount deg 0 = 1 := by
  classical
  have h : effDivisors deg 0 = {0} := by
    ext D
    simp only [effDivisors, Set.mem_ofPred_eq, Set.mem_singleton_iff, Nat.cast_zero]
    constructor
    · rintro ⟨hD, hsum⟩
      have hterm : ∀ x ∈ D.support, D x * (deg x : ℤ) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun x _ =>
          mul_nonneg (hD x) (Int.natCast_nonneg _)).mp hsum
      ext x
      by_cases hx : x ∈ D.support
      · have := hterm x hx
        rcases mul_eq_zero.mp this with h | h
        · simpa using h
        · exact absurd h (by exact_mod_cast (hpos x).ne')
      · simpa using hx
    · rintro rfl
      simp
  rw [effCount, h, Set.ncard_singleton]

/-- **The Weil bound from the zeta function**, in the abstract setting of
`ZetaCoefficients.lean`.  Suppose that the zeta function `Z(t) = ∑ A_n tⁿ` satisfies
`Z(t) (1 - t) (1 - q t) = p(t)` for an integral polynomial `p` of degree at most `2 g`, and that
`N_k = ∑_{d ∣ k} d B_d` satisfies `|N_k - (q ^ k + 1)| ≤ C √q ^ k` along the multiples `k = s n`
(`n ≥ N₀`) of some `s ≠ 0`.  Then the number `B_1` of places of degree one satisfies
`B_1 ≤ q + 1 + 2 g √q`. -/
theorem weil_of_zeta {Pl : Type*} {deg : Pl → ℕ} (hpos : ∀ x, 0 < deg x)
    (hfin : ∀ d, {x | deg x = d}.Finite) {q : ℕ} (hq : 0 < q) {g : ℕ} (p : Polynomial ℤ)
    (hpdeg : p.natDegree ≤ 2 * g)
    (hZ : PowerSeries.mk (fun n => (effCount deg n : ℤ)) * (1 - PowerSeries.X) *
      (1 - PowerSeries.C (q : ℤ) * PowerSeries.X) = (p : PowerSeries ℤ))
    {C : ℝ} {s N₀ : ℕ} (hs : s ≠ 0)
    (hbound : ∀ n ≥ N₀, |(placeSum deg (s * n) : ℝ) - ((q : ℝ) ^ (s * n) + 1)| ≤
      C * Real.sqrt q ^ (s * n)) :
    ({x | deg x = 1}.ncard : ℝ) ≤ q + 1 + 2 * g * Real.sqrt q := by
  -- the constant coefficient of the numerator is `A_0 = 1`
  have hp0 : p.coeff 0 = 1 := by
    have h0 := congrArg PowerSeries.constantCoeff hZ
    simp only [map_mul, map_sub, map_one, PowerSeries.constantCoeff_X,
      mul_zero, sub_zero, mul_one, Polynomial.constantCoeff_coe] at h0
    rw [← h0, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk,
      effCount_zero hpos, Nat.cast_one]
  obtain ⟨α, hα⟩ := exists_zetaSeries_factors _ _ p hp0 hZ
  have hα' : zetaSeries deg ℂ *
      ((1 - PowerSeries.X) * (1 - PowerSeries.C (q : ℂ) * PowerSeries.X)) =
        ∏ i ∈ Finset.univ, (1 - PowerSeries.C (α i) * PowerSeries.X) := by
    rw [← mul_assoc, ← hα]
    simp [zetaSeries]
  have hN : ∀ k, 1 ≤ k → ((placeSum deg k : ℝ) : ℂ) = ((q : ℝ) : ℂ) ^ k + 1 - ∑ i, α i ^ k := by
    intro k hk
    have := placeSum_eq_of_zeta_mul_eq_prod hpos hfin (q : ℂ) Finset.univ α hα' (k := k) (by omega)
    push_cast
    exact this
  have hmain := le_of_power_sums (Nat.cast_pos.mpr hq) (fun k => (placeSum deg k : ℝ)) α hN hs
    hbound
  have h1 : (placeSum deg 1 : ℝ) = ({x | deg x = 1}.ncard : ℝ) := by
    simp [placeSum]
  rw [h1, Fintype.card_fin] at hmain
  have hdeg : (p.natDegree : ℝ) ≤ 2 * g := by exact_mod_cast hpdeg
  nlinarith [Real.sqrt_nonneg (q : ℝ)]

end MaximalLinearCombinations.Weil
