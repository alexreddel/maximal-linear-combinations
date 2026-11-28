module

public import Mathlib.RingTheory.PowerSeries.Trunc

import Mathlib.Tactic.Ring

/-!
# The zeta numerator from a coefficient recurrence

The eventual recurrence for the counts of effective divisors makes the formal
series a polynomial after multiplication by the two denominator factors. The
degree bound is the last coefficient that can survive this multiplication.
-/

@[expose] public section

namespace MaximalLinearCombinations.Weil

open PowerSeries

private theorem coeff_zetaNumerator {R : Type*} [CommRing R]
    (a : ℕ → R) (q : R) (n : ℕ) :
    coeff n (mk a * (1 - X) * (1 - C q * X)) =
      a n - (if 1 ≤ n then (q + 1) * a (n - 1) else 0) +
        (if 2 ≤ n then q * a (n - 2) else 0) := by
  have h : mk a * (1 - X) * (1 - C q * X) =
      mk a - (C (q + 1) * mk a) * X ^ 1 + (C q * mk a) * X ^ 2 := by
    rw [map_add, map_one]
    ring
  rw [h, map_add, map_sub]
  simp only [coeff_mul_X_pow', coeff_C_mul, coeff_mk]

/-- An eventual second-order recurrence gives a polynomial zeta numerator of degree at
most `d`. When `d = 0`, the first coefficient must also obey the boundary recurrence. -/
theorem exists_zetaNumerator_of_recurrence {R : Type*} [CommRing R]
    (a : ℕ → R) (q : R) (d : ℕ)
    (hrec : ∀ n : ℕ, d ≤ n + 1 → a (n + 2) + q * a n = (q + 1) * a (n + 1))
    (hfirst : d = 0 → a 1 = (q + 1) * a 0) :
    ∃ p : Polynomial R, p.natDegree ≤ d ∧ p.coeff 0 = a 0 ∧
      mk a * (1 - X) * (1 - C q * X) = (p : PowerSeries R) := by
  let z : PowerSeries R := mk a * (1 - X) * (1 - C q * X)
  have hz (n : ℕ) (hn : d < n) : coeff n z = 0 := by
    change coeff n (mk a * (1 - X) * (1 - C q * X)) = 0
    rw [coeff_zetaNumerator]
    by_cases htwo : 2 ≤ n
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' htwo
      rw [ite_eq_left (show 1 ≤ m + 2 by omega), ite_eq_left (show 2 ≤ m + 2 by omega),
        show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      rw [sub_add_eq_add_sub, hrec m (by omega), sub_self]
    · have hn₁ : n = 1 := by omega
      subst n
      simpa using sub_eq_zero.mpr (hfirst (by omega))
  refine ⟨trunc (d + 1) z, Nat.lt_succ_iff.mp (natDegree_trunc_lt z d), ?_, ?_⟩
  · rw [coeff_trunc, ite_eq_left (Nat.zero_lt_succ d)]
    change coeff 0 (mk a * (1 - X) * (1 - C q * X)) = a 0
    simp [coeff_zetaNumerator]
  · change z = _
    apply PowerSeries.ext
    intro n
    rw [Polynomial.coeff_coe, coeff_trunc]
    split_ifs with hn
    · rfl
    · exact hz n (by omega)

private theorem zetaRecurrence_of_formula (a : ℕ → ℤ) {q : ℤ} (hq : q ≠ 1) (h : ℤ) (g : ℕ)
    (ha : ∀ n : ℕ, 2 * g ≤ n + 1 → (q - 1) * a n = h * (q ^ (n + 1 - g) - 1))
    (n : ℕ) (hn : 2 * g ≤ n + 1) :
    a (n + 2) + q * a n = (q + 1) * a (n + 1) := by
  have h₀ := ha n hn
  have h₁ := ha (n + 1) (by omega)
  have h₂ := ha (n + 2) (by omega)
  rw [show n + 1 + 1 - g = (n + 1 - g) + 1 by omega, pow_succ] at h₁
  rw [show n + 2 + 1 - g = (n + 1 - g) + 2 by omega, pow_add] at h₂
  have hzero : (q - 1) * (a (n + 2) + q * a n - (q + 1) * a (n + 1)) = 0 := by
    calc
      _ = (q - 1) * a (n + 2) + q * ((q - 1) * a n) -
            (q + 1) * ((q - 1) * a (n + 1)) := by ring
      _ = 0 := by rw [h₂, h₁, h₀]; ring
  exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hq))

private theorem zetaFirst_of_genus_zero (a : ℕ → ℤ) {q : ℤ} (hq : q ≠ 1) (h : ℤ)
    (ha : ∀ n : ℕ, (q - 1) * a n = h * (q ^ (n + 1) - 1)) :
    a 1 = (q + 1) * a 0 := by
  have h₀ := ha 0
  have h₁ := ha 1
  have hzero : (q - 1) * (a 1 - (q + 1) * a 0) = 0 := by
    calc
      _ = (q - 1) * a 1 - (q + 1) * ((q - 1) * a 0) := by ring
      _ = 0 := by rw [h₁, h₀]; ring
  exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hq))

/-- If the effective-divisor counts satisfy their large-degree formula, the zeta numerator
has integer coefficients and degree at most twice the genus. The formula is expressed
after multiplying by `q - 1`. -/
theorem exists_zetaNumerator_of_formula (a : ℕ → ℤ) {q : ℤ} (hq : q ≠ 1) (h : ℤ) (g : ℕ)
    (ha : ∀ n : ℕ, 2 * g ≤ n + 1 → (q - 1) * a n = h * (q ^ (n + 1 - g) - 1)) :
    ∃ p : Polynomial ℤ, p.natDegree ≤ 2 * g ∧ p.coeff 0 = a 0 ∧
      mk a * (1 - X) * (1 - C q * X) = (p : PowerSeries ℤ) := by
  refine exists_zetaNumerator_of_recurrence a q (2 * g) (zetaRecurrence_of_formula a hq h g ha) ?_
  intro hg
  have hg₀ : g = 0 := by omega
  subst g
  exact zetaFirst_of_genus_zero a hq h fun n => by simpa using ha n (by omega)

end MaximalLinearCombinations.Weil
