module

import Mathlib.Tactic.Ring

public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Averaging weights over a finite group

Let `w : G → ℝ` be weights on a finite group with `∑_g w g ≥ total` and `w g ≤ upper` for all
`g`.  Then every single weight is at least `total - (|G| - 1) upper`.  If moreover the weights on
a subgroup `H` average to at most `quotient`, then `quotient ≥ total - (|G| - 1) upper`.  This is
how a lower bound for the total number of twisted rational points over a Galois group, together
with upper bounds for each twist, gives a lower bound for the subcover.
-/

public section

namespace MaximalLinearCombinations.Weil

/-- Subtracting uniform upper bounds on all the other summands bounds a particular
summand below. -/
theorem sub_card_mul_le_of_le_sum_of_le {ι : Type*} [Fintype ι] (a : ι → ℝ) (i : ι)
    {total upper : ℝ} (hTotal : total ≤ ∑ j, a j) (hUpper : ∀ j ≠ i, a j ≤ upper) :
    total - ((Fintype.card ι : ℝ) - 1) * upper ≤ a i := by
  classical
  have hι : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  have hcard : ((Finset.univ.erase i).card : ℝ) = (Fintype.card ι : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Nat.cast_sub hι,
      Nat.cast_one]
  have hrest : ∑ j ∈ Finset.univ.erase i, a j ≤ ((Fintype.card ι : ℝ) - 1) * upper := by
    calc
      _ ≤ ∑ _j ∈ Finset.univ.erase i, upper :=
        Finset.sum_le_sum fun j hj => hUpper j (Finset.mem_erase.mp hj).1
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hcard]
  apply sub_le_iff_le_add.mpr
  calc
    total ≤ ∑ j, a j := hTotal
    _ = a i + ∑ j ∈ Finset.univ.erase i, a j := by
      rw [add_comm, Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    _ ≤ _ := add_le_add_right hrest (a i)

section WeightedTwists

variable {G : Type*} [Group G] [Fintype G]

/-- If the weights on `G` sum to at least `total`, are bounded by `upper`, and sum over `H` to at
most `quotient * |H|`, then `total - (|G| - 1) upper ≤ quotient`. -/
theorem lower_bound_of_weighted_twists (H : Subgroup G) [Fintype H] (w : G → ℝ)
    {total upper quotient : ℝ} (hTotal : total ≤ ∑ g, w g)
    (hQuotient : ∑ h : H, w (h : G) ≤ quotient * Fintype.card H)
    (hUpper : ∀ g, w g ≤ upper) :
    total - ((Fintype.card G : ℝ) - 1) * upper ≤ quotient := by
  classical
  have hcard : (0 : ℝ) < Fintype.card H := by exact_mod_cast Fintype.card_pos (α := H)
  apply (mul_le_mul_iff_left₀ hcard).mp
  calc
    _ = ∑ _h : H, (total - ((Fintype.card G : ℝ) - 1) * upper) := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_comm]
    _ ≤ ∑ h : H, w (h : G) := Finset.sum_le_sum fun h _ =>
      sub_card_mul_le_of_le_sum_of_le w h.val hTotal (fun g _ => hUpper g)
    _ ≤ _ := hQuotient

/-- The form used for Galois covers: total weight at least `|G| (expected - loss)` and each weight
at most `expected + error`. -/
theorem lower_bound_of_weighted_twists_with_errors (H : Subgroup G) [Fintype H] (w : G → ℝ)
    {expected loss error quotient : ℝ}
    (hTotal : (Fintype.card G : ℝ) * (expected - loss) ≤ ∑ g, w g)
    (hQuotient : ∑ h : H, w (h : G) ≤ quotient * Fintype.card H)
    (hUpper : ∀ g, w g ≤ expected + error) :
    expected - (Fintype.card G : ℝ) * loss -
      ((Fintype.card G : ℝ) - 1) * error ≤ quotient := by
  have h := lower_bound_of_weighted_twists H w hTotal hQuotient hUpper
  convert h using 1
  ring

end WeightedTwists

end MaximalLinearCombinations.Weil
