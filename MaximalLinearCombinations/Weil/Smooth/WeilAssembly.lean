module

public import MaximalLinearCombinations.Weil.Smooth.BombieriDegree
public import MaximalLinearCombinations.Weil.Smooth.ZetaUpperBound
public import MaximalLinearCombinations.Weil.Smooth.ZetaCoefficients
public import MaximalLinearCombinations.Weil.Smooth.BoundedPlaceDegree
public import Mathlib.FieldTheory.Finite.Basic

/-!
# The two-sided point-count estimate

Bombieri's upper estimate (`BombieriDegree.lean`) together with a lower estimate along an
arithmetic progression gives the two-sided estimate `|N_{s n} - (q^{s n} + 1)| ≤ C √q^{s n}`
from which the zeta function yields the Weil bound (`twoSided_of_lowerEstimate`).
-/

@[expose] public section

namespace MaximalLinearCombinations.Weil

variable {E K : Type*} [Field E] [Field K] [Algebra E K]

/-- **The two-sided estimate.** Over a finite field, given a Riemann bound and a place of degree
one, a lower estimate for `N_r` along an arithmetic progression of `r` combines with Bombieri's
upper estimate into the two-sided estimate needed by the zeta-function endgame. -/
theorem twoSided_of_lowerEstimate (hK : IsFunctionField E K) [Fintype E] (γ : ℕ)
    (hR : ∀ D : Divisor E K, divisorDeg D + 1 - (γ : ℤ) ≤ (ell D : ℤ))
    {P₀ : Place E K} (hP₀ : P₀.deg = 1)
    (hlow : ∃ C : ℝ, ∃ s N₀ : ℕ, s ≠ 0 ∧ ∀ n ≥ N₀,
      ((Fintype.card E : ℝ) ^ (s * n) + 1) - C * Real.sqrt (Fintype.card E) ^ (s * n) ≤
        (placeSum (Place.deg (E := E) (K := K)) (s * n) : ℝ)) :
    ∃ C : ℝ, ∃ s N₀ : ℕ, s ≠ 0 ∧ ∀ n ≥ N₀,
      |(placeSum (Place.deg (E := E) (K := K)) (s * n) : ℝ) -
        ((Fintype.card E : ℝ) ^ (s * n) + 1)| ≤ C * Real.sqrt (Fintype.card E) ^ (s * n) := by
  obtain ⟨C, s, N₀, hs, hlow⟩ := hlow
  obtain ⟨p, hchar⟩ := CharP.exists E
  have hp : p.Prime := CharP.char_is_prime E p
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, -, hcard⟩ := FiniteField.card E p
  set q : ℕ := Fintype.card E
  have hp2 : 2 ≤ p := hp.two_le
  have ha : 1 ≤ (a : ℕ) := a.pos
  refine ⟨max C (2 * γ + 1), 2 * s, N₀ + (γ ^ 2 + 3 * γ + 2), by omega, fun n hn => ?_⟩
  set r := 2 * s * n with hr
  have hnpos : 0 < n := by omega
  have hrpos : 0 < r := by positivity
  -- the lower half, from the hypothesis at `2 n`
  have hlo := hlow (2 * n) (by omega)
  rw [show s * (2 * n) = r by rw [hr]; ring] at hlo
  -- the upper half, from Bombieri with `e = a s n`
  set e := (a : ℕ) * s * n with he
  have hQ : q ^ r = p ^ (2 * e) := by
    rw [hcard, ← pow_mul, hr, he]
    ring_nf
  have hlarge : γ ^ 2 + 3 * γ + 1 < p ^ e := by
    have h1 : n ≤ e := by
      rw [he]
      nlinarith [Nat.one_le_iff_ne_zero.mpr hs]
    have h2 : e < 2 ^ e := Nat.lt_two_pow_self
    have h3 : 2 ^ e ≤ p ^ e := Nat.pow_le_pow_left hp2 e
    omega
  obtain ⟨hfin, hup⟩ := sum_deg_places_deg_dvd_le_bombieri hK hQ γ hR hlarge hP₀
  rw [← placeSum_eq_sum_deg_dvd _ hrpos.ne' hfin] at hup
  have hsq : Real.sqrt (q : ℝ) ^ r = (p : ℝ) ^ e := by
    rw [hr, show 2 * s * n = 2 * (s * n) by ring, sqrt_pow_two_mul _ (Nat.cast_nonneg _), hcard]
    push_cast
    rw [← pow_mul, he]
    ring_nf
  have hup' : (placeSum (Place.deg (E := E) (K := K)) r : ℝ) ≤
      (q : ℝ) ^ r + (2 * γ + 1) * Real.sqrt (q : ℝ) ^ r := by
    rw [hsq]
    exact_mod_cast hup
  have hsqpos : 0 ≤ Real.sqrt (q : ℝ) ^ r := by positivity
  rw [abs_le]
  constructor
  · have : C * Real.sqrt (q : ℝ) ^ r ≤ max C (2 * γ + 1) * Real.sqrt (q : ℝ) ^ r :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hsqpos
    linarith
  · have : ((2 * γ + 1 : ℕ) : ℝ) * Real.sqrt (q : ℝ) ^ r ≤
        max C (2 * γ + 1) * Real.sqrt (q : ℝ) ^ r := by
      refine mul_le_mul_of_nonneg_right ?_ hsqpos
      push_cast
      exact le_max_right _ _
    push_cast at this
    linarith

end MaximalLinearCombinations.Weil
