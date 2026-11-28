module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Summing twisted weights over fibers

Exact local counts on good fibers give a lower bound on the total twisted
weight. If all remaining terms lie in a fixed finite exceptional set, its
weight also bounds the error from above.
-/

@[expose] public section

namespace MaximalLinearCombinations.Weil

/-- Sum the exact weights over the good fibers. The contribution of each
index on the remaining fibers is at most the weight of the exceptional set. -/
theorem sum_weighted_fibers_bounds {I X Y : Type*} [Fintype I] [DecidableEq Y]
    (ρ : X → Y) (wX : X → ℕ) (wY : Y → ℕ)
    (S : I → Finset X) (D : Finset Y) (U : Finset X)
    (hExact : ∀ y ∈ D,
      (∑ i, ∑ x ∈ (S i).filter (fun x => ρ x = y), wX x) = Fintype.card I * wY y)
    (hOutside : ∀ i x, x ∈ S i → ρ x ∉ D → x ∈ U) :
    Fintype.card I * (∑ y ∈ D, wY y) ≤ ∑ i, ∑ x ∈ S i, wX x ∧
    (∑ i, ∑ x ∈ S i, wX x) ≤ Fintype.card I * (∑ y ∈ D, wY y) +
      Fintype.card I * (∑ x ∈ U, wX x) := by
  let outsideWeight := ∑ i, ∑ x ∈ (S i).filter (fun x => ρ x ∉ D), wX x
  have hGood : (∑ i, ∑ x ∈ (S i).filter (fun x => ρ x ∈ D), wX x) =
      Fintype.card I * (∑ y ∈ D, wY y) := by
    simp_rw [← Finset.sum_fiberwise_eq_sum_filter]
    rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl hExact
  have hSplit : (∑ i, ∑ x ∈ S i, wX x) =
      Fintype.card I * (∑ y ∈ D, wY y) + outsideWeight := by
    rw [← hGood, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ =>
      (Finset.sum_filter_add_sum_filter_not (S i) (fun x => ρ x ∈ D) wX).symm
  have hOutsideWeight : outsideWeight ≤ Fintype.card I * (∑ x ∈ U, wX x) := by
    calc
      outsideWeight ≤ ∑ _i : I, ∑ x ∈ U, wX x := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => Nat.zero_le _)
        intro x hx
        exact hOutside i x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul]
  rw [hSplit]
  exact ⟨Nat.le_add_right _ _, Nat.add_le_add_left hOutsideWeight _⟩

end MaximalLinearCombinations.Weil
