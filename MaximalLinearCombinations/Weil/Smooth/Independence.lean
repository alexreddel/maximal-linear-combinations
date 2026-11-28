module

public import MaximalLinearCombinations.Weil.Smooth.Transcendental
public import Mathlib.RingTheory.Valuation.Basic
public import Mathlib.RingTheory.Localization.Module
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.Algebra.Polynomial.EraseLead
public import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Elements with distinct small values are linearly independent

Let `v` be a valuation on `K` that is trivial on `E`, and let `x ∈ K` be nonzero with
`v x < 1`.  Elements `y i` whose values are pairwise distinct and lie in the interval
`[v x, 1)` are linearly independent over `E(x)` (Stichtenoth, Lemma 1.1.5).

Consequently, when `K/E(x)` is finite, `v` takes only finitely many values in `[v x, 1)`, at most
`[K : E(x)]` of them.  This is what makes the valuation rings of a function field discrete.
-/

@[expose] public section

open Polynomial IntermediateField
open scoped algebraAdjoinAdjoin

namespace MaximalLinearCombinations.Weil

variable {E K Γ : Type*} [Field E] [Field K] [Algebra E K] [LinearOrderedCommGroupWithZero Γ]
  (v : Valuation K Γ)

/-- Polynomials over `E` evaluated at an element of value at most one have value at most one. -/
theorem valuation_aeval_le_one (hE : ∀ a : E, a ≠ 0 → v (algebraMap E K a) = 1) {x : K}
    (hx : v x ≤ 1) (p : E[X]) : v (aeval x p) ≤ 1 := by
  rw [aeval_eq_sum_range]
  refine v.map_sum_le fun i _ => ?_
  rw [Algebra.smul_def, map_mul, map_pow]
  by_cases hc : p.coeff i = 0
  · simp [hc]
  · rw [hE _ hc, one_mul]
    exact pow_le_one' hx i

theorem aeval_eq_coeff_zero_add (x : K) (p : E[X]) :
    aeval x p = algebraMap E K (p.coeff 0) + x * aeval x p.divX := by
  conv_lhs => rw [← divX_mul_X_add p]
  simp only [map_add, map_mul, aeval_X, aeval_C]
  ring

/-- The core of the independence argument: a relation `∑ q i (x) y i = 0` in which some
`q i` has a nonzero constant term is impossible. -/
theorem not_sum_aeval_mul_eq_zero (hE : ∀ a : E, a ≠ 0 → v (algebraMap E K a) = 1) {x : K}
    (hx0 : x ≠ 0) (hx1 : v x < 1) {ι : Type*} (y : ι → K)
    (hinj : Function.Injective fun i => v (y i)) (hlow : ∀ i, v x ≤ v (y i))
    (hup : ∀ i, v (y i) < 1) (s : Finset ι) (q : ι → E[X])
    (hq : ∃ i ∈ s, (q i).coeff 0 ≠ 0) : ∑ i ∈ s, aeval x (q i) * y i ≠ 0 := by
  classical
  set J := s.filter fun i => (q i).coeff 0 ≠ 0
  have hJ : J.Nonempty := by
    obtain ⟨i, hi, hqi⟩ := hq
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, hqi⟩⟩
  obtain ⟨j, hjJ, hjmax⟩ := J.exists_max_image (fun i => v (y i)) hJ
  obtain ⟨hjs, hqj⟩ := Finset.mem_filter.mp hjJ
  have hvx : 0 < v x := zero_lt_iff.mpr ((v.ne_zero_iff).mpr hx0)
  have hyj : 0 < v (y j) := hvx.trans_le (hlow j)
  -- the `j`-th term has value `v (y j)`
  have hterm_j : v (aeval x (q j) * y j) = v (y j) := by
    rw [map_mul, aeval_eq_coeff_zero_add, Valuation.map_add_eq_of_lt_left, hE _ hqj, one_mul]
    rw [hE _ hqj, map_mul]
    calc v x * v (aeval x (q j).divX) ≤ v x * 1 :=
          mul_le_mul_right (valuation_aeval_le_one v hE hx1.le _) _
      _ = v x := mul_one _
      _ < 1 := hx1
  -- every other term is strictly smaller
  have hterm_i : ∀ i ∈ s.erase j, v (aeval x (q i) * y i) < v (y j) := by
    intro i hi
    obtain ⟨hij, his⟩ := Finset.mem_erase.mp hi
    by_cases hqi : (q i).coeff 0 = 0
    · rw [aeval_eq_coeff_zero_add, hqi, map_zero, zero_add, map_mul, map_mul]
      calc v x * v (aeval x (q i).divX) * v (y i) ≤ v x * 1 * v (y i) :=
            mul_le_mul_left (mul_le_mul_right (valuation_aeval_le_one v hE hx1.le _) _) _
        _ = v x * v (y i) := by rw [mul_one]
        _ < v x * 1 := mul_lt_mul_of_pos_left (hup i) hvx
        _ = v x := mul_one _
        _ ≤ v (y j) := hlow j
    · have hle : v (y i) ≤ v (y j) := hjmax i (Finset.mem_filter.mpr ⟨his, hqi⟩)
      rw [map_mul]
      calc v (aeval x (q i)) * v (y i) ≤ 1 * v (y i) :=
            mul_le_mul_left (valuation_aeval_le_one v hE hx1.le _) _
        _ = v (y i) := one_mul _
        _ < v (y j) := lt_of_le_of_ne hle fun h => hij (hinj h)
  intro hsum
  rw [← Finset.add_sum_erase s _ hjs] at hsum
  have hlt : v (∑ i ∈ s.erase j, aeval x (q i) * y i) < v (aeval x (q j) * y j) := by
    rw [hterm_j]
    exact v.map_sum_lt' hyj hterm_i
  have := Valuation.map_add_eq_of_lt_left v hlt
  rw [hsum, map_zero, hterm_j] at this
  exact hyj.ne this

/-- A family is linearly independent over `E[x]` as soon as no relation `∑ q i (x) y i = 0` has a
coefficient `q i` with nonzero constant term. -/
theorem linearIndependent_of_forall_coeff_zero_ne {x : K} (hx0 : x ≠ 0) {ι : Type*} (y : ι → K)
    (hcore : ∀ (s : Finset ι) (q : ι → E[X]), (∃ i ∈ s, (q i).coeff 0 ≠ 0) →
      ∑ i ∈ s, aeval x (q i) * y i ≠ 0) :
    LinearIndependent (Algebra.adjoin E {x}) y := by
  classical
  rw [linearIndependent_iff']
  intro s g hg i hi
  have hrange (j) : ∃ p : E[X], aeval x p = (g j : K) := by
    rw [← AlgHom.mem_range, ← Algebra.adjoin_singleton_eq_range_aeval]
    exact (g j).2
  choose p hp using hrange
  by_contra hgi
  have hpi : p i ≠ 0 := by
    intro h
    apply hgi
    ext
    rw [← hp, h, map_zero]
    rfl
  -- divide every `p j` by the largest power `X ^ k` dividing all of them
  let N := s.filter fun j => p j ≠ 0
  have hN : N.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, hpi⟩⟩
  set k := (N.image fun j => (p j).natTrailingDegree).min' (hN.image _) with hk
  have hdvd (j) : ∃ q : E[X], j ∈ s → p j = X ^ k * q := by
    by_cases hj : j ∈ s ∧ p j ≠ 0
    · obtain ⟨q, hq⟩ : X ^ k ∣ p j := by
        rw [X_pow_dvd_iff]
        exact fun d hd => coeff_eq_zero_of_lt_natTrailingDegree (hd.trans_le
          (Finset.min'_le _ _ (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr hj, rfl⟩)))
      exact ⟨q, fun _ => hq⟩
    · exact ⟨0, fun hjs => by simpa using not_and.mp hj hjs⟩
  choose q hq using hdvd
  obtain ⟨j₀, hj₀N, hj₀k⟩ := Finset.mem_image.mp
    (Finset.min'_mem (N.image fun j => (p j).natTrailingDegree) (hN.image _))
  obtain ⟨hj₀s, hpj₀⟩ := Finset.mem_filter.mp hj₀N
  refine hcore s q ⟨j₀, hj₀s, ?_⟩ ?_
  · have h1 : (p j₀).coeff (0 + k) = (q j₀).coeff 0 := by rw [hq j₀ hj₀s, coeff_X_pow_mul]
    rw [← h1, zero_add, hk, ← hj₀k]
    exact mt trailingCoeff_eq_zero.mp hpj₀
  · have hsum : x ^ k * ∑ j ∈ s, aeval x (q j) * y j = 0 := by
      rw [Finset.mul_sum, ← hg]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Subalgebra.smul_def, ← hp, hq j hj, map_mul, map_pow, aeval_X, smul_eq_mul, mul_assoc]
    exact (mul_eq_zero.mp hsum).resolve_left (pow_ne_zero _ hx0)

/-- **Stichtenoth, Lemma 1.1.5.** Elements whose values are pairwise distinct and lie in
`[v x, 1)` are linearly independent over `E[x]`. -/
theorem linearIndependent_of_injective_valuation (hE : ∀ a : E, a ≠ 0 → v (algebraMap E K a) = 1)
    {x : K} (hx0 : x ≠ 0) (hx1 : v x < 1) {ι : Type*} (y : ι → K)
    (hinj : Function.Injective fun i => v (y i)) (hlow : ∀ i, v x ≤ v (y i))
    (hup : ∀ i, v (y i) < 1) : LinearIndependent (Algebra.adjoin E {x}) y :=
  linearIndependent_of_forall_coeff_zero_ne hx0 y
    (not_sum_aeval_mul_eq_zero v hE hx0 hx1 y hinj hlow hup)

/-- The same independence over the field `E(x)`. -/
theorem linearIndependent_adjoin_of_injective_valuation
    (hE : ∀ a : E, a ≠ 0 → v (algebraMap E K a) = 1)
    {x : K} (hx0 : x ≠ 0) (hx1 : v x < 1) {ι : Type*} (y : ι → K)
    (hinj : Function.Injective fun i => v (y i)) (hlow : ∀ i, v x ≤ v (y i))
    (hup : ∀ i, v (y i) < 1) : LinearIndependent E⟮x⟯ y :=
  (LinearIndependent.iff_fractionRing (Algebra.adjoin E {x}) E⟮x⟯).mp
    (linearIndependent_of_injective_valuation v hE hx0 hx1 y hinj hlow hup)

/-- The values of `v` in `[v x, 1)`. -/
def valuesBelowOne (x : K) : Set Γ :=
  {γ | ∃ y, v y = γ ∧ v x ≤ γ ∧ γ < 1}

/-- If `K/E(x)` is finite, `v` takes at most `[K : E(x)]` values in `[v x, 1)`. -/
theorem finite_valuesBelowOne (hE : ∀ a : E, a ≠ 0 → v (algebraMap E K a) = 1)
    {x : K} (hx0 : x ≠ 0) (hx1 : v x < 1) [FiniteDimensional E⟮x⟯ K] :
    (valuesBelowOne v x).Finite ∧ (valuesBelowOne v x).ncard ≤ Module.finrank E⟮x⟯ K := by
  have hch : ∀ γ : valuesBelowOne v x, ∃ y, v y = γ := fun γ => by
    obtain ⟨y, hy, -⟩ := γ.2
    exact ⟨y, hy⟩
  choose f hf using hch
  have hli : LinearIndependent E⟮x⟯ f := by
    refine linearIndependent_adjoin_of_injective_valuation v hE hx0 hx1 f ?_ ?_ ?_
    · intro γ δ h
      simp only [hf] at h
      exact Subtype.ext h
    · intro γ
      rw [hf]
      exact γ.2.choose_spec.2.1
    · intro γ
      rw [hf]
      exact γ.2.choose_spec.2.2
  have hfin : Finite (valuesBelowOne v x) := hli.finite
  refine ⟨Set.toFinite _, ?_⟩
  have := Fintype.ofFinite (valuesBelowOne v x)
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
  exact hli.fintype_card_le_finrank

end MaximalLinearCombinations.Weil
