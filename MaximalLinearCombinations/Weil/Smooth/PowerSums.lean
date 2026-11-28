module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Ring

/-!
# Exponential bounds for finite complex power sums

An eventual exponential bound on a power sum bounds the norm of each root.
For a weighted sum over distinct roots, applying the difference operator
`T (n + 1) - b * T n` removes the term with root `b` and preserves the
exponential rate. This reduces the estimate to the case of a single root.
-/

@[expose] public section

namespace MaximalLinearCombinations.Weil

/-- An eventual bound of rate `r` on a weighted power sum over distinct roots bounds the norm of
each root `a` with nonzero weight. The proof removes the other roots one at a time. -/
private theorem norm_le_of_weighted_power_sum_bound (s : Finset ℂ) (a : ℂ)
    (ha : a ∉ s) (w : ℂ → ℂ) (hwa : w a ≠ 0)
    {r : ℝ} (hr : 0 < r) (C : ℝ) (N : ℕ)
    (h : ∀ n ≥ N, ‖w a * a ^ n + ∑ z ∈ s, w z * z ^ n‖ ≤ C * r ^ n) :
    ‖a‖ ≤ r := by
  induction s using Finset.induction_on generalizing w C with
  | empty =>
    simp only [Finset.sum_empty, add_zero, norm_mul, norm_pow] at h
    by_contra! har
    have hratio : 1 < ‖a‖ / r := (lt_div_iff₀ hr).2 (by simpa using har)
    have hwpos : 0 < ‖w a‖ := norm_pos_iff.mpr hwa
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (C / ‖w a‖) hratio
    have hbound : (‖a‖ / r) ^ (n + N) ≤ C / ‖w a‖ := by
      apply (le_div_iff₀ hwpos).2
      rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (pow_pos hr _), mul_comm (‖a‖ ^ (n + N))]
      exact h _ (by omega)
    exact hn.not_ge ((pow_le_pow_right₀ hratio.le (Nat.le_add_right n N)).trans hbound)
  | insert b s hb ih =>
    have has : a ∉ s := fun hs => ha (Finset.mem_insert_of_mem hs)
    have hab : a ≠ b := fun e => ha (e ▸ Finset.mem_insert_self b s)
    refine ih has (fun z => w z * (z - b)) (mul_ne_zero hwa (sub_ne_zero.mpr hab))
      (C * (r + ‖b‖)) ?_
    intro n hn
    let T (k : ℕ) : ℂ := w a * a ^ k + ∑ z ∈ insert b s, w z * z ^ k
    have hterm (z : ℂ) : w z * z ^ (n + 1) - b * (w z * z ^ n) =
        w z * (z - b) * z ^ n := by rw [pow_succ]; ring
    have hsum : (∑ z ∈ insert b s, w z * z ^ (n + 1)) -
        b * (∑ z ∈ insert b s, w z * z ^ n) = ∑ z ∈ s, w z * (z - b) * z ^ n := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      simp_rw [hterm]
      simp [Finset.sum_insert hb]
    have hT : T (n + 1) - b * T n =
        w a * (a - b) * a ^ n + ∑ z ∈ s, w z * (z - b) * z ^ n := by
      calc
        _ = (w a * a ^ (n + 1) - b * (w a * a ^ n)) +
            ((∑ z ∈ insert b s, w z * z ^ (n + 1)) -
              b * (∑ z ∈ insert b s, w z * z ^ n)) := by dsimp [T]; ring
        _ = _ := by rw [hterm, hsum]
    calc
      _ = ‖T (n + 1) - b * T n‖ := congrArg norm hT.symm
      _ ≤ ‖T (n + 1)‖ + ‖b‖ * ‖T n‖ := by
        simpa only [norm_mul] using norm_sub_le (T (n + 1)) (b * T n)
      _ ≤ C * r ^ (n + 1) + ‖b‖ * (C * r ^ n) :=
        add_le_add (h _ (by omega)) (mul_le_mul_of_nonneg_left (h _ hn) (norm_nonneg _))
      _ = _ := by rw [pow_succ]; ring

variable {ι : Type*} [Fintype ι]

/-- An eventual bound of rate `r > 0` for the power sums of a finite family
bounds the norm of every root by `r`. The family can have repeated roots. -/
theorem norm_le_of_power_sum_bound (α : ι → ℂ) {r C : ℝ} {N : ℕ} (hr : 0 < r)
    (h : ∀ n ≥ N, ‖∑ i, α i ^ n‖ ≤ C * r ^ n) (i : ι) : ‖α i‖ ≤ r := by
  classical
  let s := Finset.univ.image α
  let w (z : ℂ) : ℂ := ((Finset.univ.filter fun j => α j = z).card : ℕ)
  have hi : α i ∈ s := Finset.mem_image_of_mem α (Finset.mem_univ i)
  have hwi : w (α i) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨i, by simp⟩).ne'
  refine norm_le_of_weighted_power_sum_bound (s.erase (α i)) (α i)
    (Finset.notMem_erase _ _) w hwi hr C N ?_
  intro n hn
  rw [Finset.add_sum_erase s (fun z => w z * z ^ n) hi]
  have hsum : ∑ z ∈ s, w z * z ^ n = ∑ j, α j ^ n := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := α) (t := s) (fun j hj => Finset.mem_image_of_mem α hj) (fun j => α j ^ n)]
    refine Finset.sum_congr rfl fun z _ => ?_
    calc
      _ = ∑ _ ∈ Finset.univ.filter (fun j => α j = z), z ^ n := by
        simp [w, nsmul_eq_mul]
      _ = _ := Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]
  rw [hsum]
  exact h n hn

/-- It suffices to bound the power sums along the multiples of a fixed positive exponent. -/
theorem norm_le_of_power_sum_bound_on_multiples (α : ι → ℂ) {r C : ℝ}
    {N k : ℕ} (hr : 0 < r) (hk : k ≠ 0)
    (h : ∀ n ≥ N, ‖∑ i, α i ^ (k * n)‖ ≤ C * (r ^ k) ^ n) (i : ι) :
    ‖α i‖ ≤ r := by
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) hr.le hk).1
  rw [← norm_pow]
  exact norm_le_of_power_sum_bound (fun j => α j ^ k) (pow_pos hr k)
    (by simpa only [pow_mul] using h) i

/-- The eventual estimate for powers bounds the first power sum by the number of roots
times the exponential rate. -/
theorem norm_power_sum_le_card_mul_of_bound_on_multiples (α : ι → ℂ) {r C : ℝ}
    {N k : ℕ} (hr : 0 < r) (hk : k ≠ 0)
    (h : ∀ n ≥ N, ‖∑ i, α i ^ (k * n)‖ ≤ C * (r ^ k) ^ n) :
    ‖∑ i, α i‖ ≤ Fintype.card ι * r := by
  calc
    ‖∑ i, α i‖ ≤ ∑ i, ‖α i‖ := norm_sum_le _ _
    _ ≤ ∑ _ : ι, r :=
      Finset.sum_le_sum fun i _ => norm_le_of_power_sum_bound_on_multiples α hr hk h i
    _ = _ := by simp [nsmul_eq_mul]

end MaximalLinearCombinations.Weil
