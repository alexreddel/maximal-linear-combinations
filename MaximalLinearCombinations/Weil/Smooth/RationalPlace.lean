module

public import MaximalLinearCombinations.Weil.Smooth.Degree
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.Ring.GeomSum

/-!
# Places of degree one and the Frobenius congruence

At a place `P` of degree one the residue field is `E`, so every `x` regular at `P` is congruent
to a constant modulo `m_P`: `O_P = E + m_P`.  When `E` is finite with `q` elements, every constant
satisfies `a ^ q = a`, hence

  `x ^ q ≡ x (mod m_P)`  for every `x ∈ O_P`.

This is the congruence on which the Stepanov–Bombieri auxiliary function rests: an expression
`∑ xᵢ ^ q yᵢ` is congruent at every place of degree one to `∑ xᵢ yᵢ` (Bombieri, Séminaire
Bourbaki 1973; Stichtenoth, *Algebraic Function Fields and Codes*, Chapter 5).
-/

@[expose] public section

namespace MaximalLinearCombinations.Weil

variable {E K : Type*} [Field E] [Field K] [Algebra E K]

namespace Place

variable (P : Place E K)

/-- At a place of degree one, every element regular at `P` is congruent to a constant modulo the
maximal ideal: `O_P = E + m_P`. -/
theorem exists_v_sub_algebraMap_lt_one (hdeg : P.deg = 1) {x : K} (hx : P.v x ≤ 1) :
    ∃ a : E, P.v (x - algebraMap E K a) < 1 := by
  set π := (P.maximalIdeal.comap P.valuationRing.subtype).mkQ
  set one : P.valuationRing := ⟨1, by simp [mem_valuationRing]⟩
  set xx : P.valuationRing := ⟨x, hx⟩
  obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_ne_zero' (π one) P.residue_one_ne_zero).mp hdeg (π xx)
  refine ⟨a, ?_⟩
  have hsub : π (xx - a • one) = 0 := by
    rw [map_sub, map_smul, ha, sub_self]
  have h := (P.residue_mk_eq_zero (z := xx - a • one)).mp hsub
  simpa [xx, one, Algebra.smul_def] using h

/-- **The Frobenius congruence.** If `E` is finite with `q` elements and `P` has degree one, then
`x ^ q ≡ x` modulo `m_P` for every `x` regular at `P`. -/
theorem v_pow_card_sub_lt_one [Fintype E] (hdeg : P.deg = 1) {x : K} (hx : P.v x ≤ 1) :
    P.v (x ^ Fintype.card E - x) < 1 := by
  obtain ⟨a, ha⟩ := P.exists_v_sub_algebraMap_lt_one hdeg hx
  set c := algebraMap E K a
  set q := Fintype.card E
  have hcq : c ^ q = c := by rw [← map_pow, FiniteField.pow_card]
  have hc : P.v c ≤ 1 := P.v_algebraMap_le_one a
  set w := ∑ i ∈ Finset.range q, x ^ i * c ^ (q - 1 - i)
  have hw : P.v w ≤ 1 :=
    P.v.map_sum_le fun i _ => by
      rw [map_mul, map_pow, map_pow]
      exact mul_le_one' (pow_le_one' hx _) (pow_le_one' hc _)
  have hkey : x ^ q - x = (x - c) * (w - 1) := by
    have := geom_sum₂_mul x c q
    rw [hcq] at this
    linear_combination -this
  rw [hkey, map_mul]
  exact (mul_le_of_le_one_right' ((P.v.map_sub w 1).trans (max_le hw P.v.map_one.le))).trans_lt ha

end Place

end MaximalLinearCombinations.Weil
