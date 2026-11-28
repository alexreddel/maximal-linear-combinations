module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Elementary estimates for the counting inequality

Small facts about binomial coefficients, geometric sums and exponents used to prove the counting
inequality for degrees at least five.  Throughout, `(m + 2).choose 2` is the dimension of the
space of forms of degree `m`, and `(d + 1).choose 2 = d (d + 1) / 2` is the degree of the
extension field.
-/

@[expose] public section

namespace MaximalLinearCombinations

theorem two_mul_choose_two (n : ℕ) : 2 * (n + 2).choose 2 = (n + 2) * (n + 1) := by
  have h := Nat.add_one_mul_choose_eq (n + 1) 1
  rw [Nat.choose_one_right] at h
  linarith

theorem choose_two_succ (m : ℕ) : (m + 3).choose 2 = (m + 2).choose 2 + (m + 2) := by
  rw [Nat.choose_succ_succ' (m + 2) 1, Nat.choose_one_right, add_comm]

/-- The sum of `q ^ dim (forms of degree m)` over `1 ≤ m ≤ j` is at most twice its last term. -/
theorem sum_pow_choose_le {q : ℕ} (hq : 2 ≤ q) (j : ℕ) :
    ∑ m ∈ Finset.Icc 1 j, q ^ (m + 2).choose 2 ≤ 2 * q ^ (j + 2).choose 2 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hstep : 2 * q ^ (j + 2).choose 2 ≤ q ^ (j + 1 + 2).choose 2 := by
      have hexp : (j + 2).choose 2 + 1 ≤ (j + 1 + 2).choose 2 := by
        have : (j + 1 + 2).choose 2 = (j + 2).choose 2 + (j + 2) := choose_two_succ j
        omega
      calc 2 * q ^ (j + 2).choose 2 ≤ q * q ^ (j + 2).choose 2 := Nat.mul_le_mul_right _ hq
        _ = q ^ ((j + 2).choose 2 + 1) := by rw [pow_succ, mul_comm]
        _ ≤ q ^ (j + 1 + 2).choose 2 := Nat.pow_le_pow_right (by omega) hexp
    omega

/-- A geometric sum with ratio at least two is at most twice its last term. -/
theorem geomSum_le_two_mul {x : ℕ} (hx : 2 ≤ x) {h : ℕ} (hh : 0 < h) :
    ∑ i ∈ Finset.range h, x ^ i ≤ 2 * x ^ (h - 1) := by
  induction h, hh using Nat.le_induction with
  | base => simp
  | succ h hh ih =>
    rw [Finset.sum_range_succ, Nat.add_sub_cancel]
    have hstep : 2 * x ^ (h - 1) ≤ x ^ h := by
      calc 2 * x ^ (h - 1) ≤ x * x ^ (h - 1) := Nat.mul_le_mul_right _ hx
        _ = x ^ h := by
          rw [← pow_succ']
          congr 1
          omega
    omega

/-- The sum of the degrees `e` over the admissible pairs `(g, e)` is at most `d³ / 4`. -/
theorem four_mul_sum_pairs_le (N d : ℕ) :
    4 * ∑ g ∈ N.divisors.filter (2 ≤ ·), ∑ e ∈ Finset.Icc 1 (d / g), e ≤ d ^ 3 := by
  have hinner : ∀ g ∈ N.divisors.filter (2 ≤ ·), ∑ e ∈ Finset.Icc 1 (d / g), e ≤
      if g ≤ d then (d / 2) ^ 2 else 0 := by
    intro g hg
    have hg2 : 2 ≤ g := (Finset.mem_filter.mp hg).2
    split_ifs with hgd
    · have hle : d / g ≤ d / 2 := Nat.div_le_div_left hg2 (by norm_num)
      calc ∑ e ∈ Finset.Icc 1 (d / g), e ≤ ∑ _e ∈ Finset.Icc 1 (d / g), d / 2 :=
            Finset.sum_le_sum fun e he => (Finset.mem_Icc.mp he).2.trans hle
        _ = (d / g) * (d / 2) := by simp
        _ ≤ (d / 2) * (d / 2) := Nat.mul_le_mul_right _ hle
        _ = (d / 2) ^ 2 := (sq _).symm
    · have : d / g = 0 := Nat.div_eq_of_lt (by omega)
      simp [this]
  have hsum : ∑ g ∈ N.divisors.filter (2 ≤ ·), ∑ e ∈ Finset.Icc 1 (d / g), e ≤
      d * (d / 2) ^ 2 := by
    calc ∑ g ∈ N.divisors.filter (2 ≤ ·), ∑ e ∈ Finset.Icc 1 (d / g), e
        ≤ ∑ g ∈ N.divisors.filter (2 ≤ ·), if g ≤ d then (d / 2) ^ 2 else 0 :=
          Finset.sum_le_sum hinner
      _ = ∑ g ∈ (N.divisors.filter (2 ≤ ·)).filter (· ≤ d), (d / 2) ^ 2 :=
          (Finset.sum_filter _ _).symm
      _ = ((N.divisors.filter (2 ≤ ·)).filter (· ≤ d)).card * (d / 2) ^ 2 := by simp
      _ ≤ d * (d / 2) ^ 2 := by
        refine Nat.mul_le_mul_right _ ?_
        have hsub : (N.divisors.filter (2 ≤ ·)).filter (· ≤ d) ⊆ Finset.Icc 1 d := fun g hg => by
          rw [Finset.mem_filter, Finset.mem_filter] at hg
          exact Finset.mem_Icc.mpr ⟨by omega, hg.2⟩
        simpa using Finset.card_le_card hsub
  have h2 : 2 * (d / 2) ≤ d := Nat.mul_div_le d 2
  calc 4 * ∑ g ∈ N.divisors.filter (2 ≤ ·), ∑ e ∈ Finset.Icc 1 (d / g), e
      ≤ 4 * (d * (d / 2) ^ 2) := Nat.mul_le_mul_left _ hsum
    _ = d * ((2 * (d / 2)) * (2 * (d / 2))) := by ring
    _ ≤ d * (d * d) := Nat.mul_le_mul_left _ (Nat.mul_le_mul h2 h2)
    _ = d ^ 3 := by ring

end MaximalLinearCombinations
