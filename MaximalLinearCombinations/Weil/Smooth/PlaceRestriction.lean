module

public import MaximalLinearCombinations.Weil.Smooth.Place
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

import Mathlib.RingTheory.Valuation.Algebraic

/-!
# Restriction of places

Pulling back the valuation ring along an algebraic extension gives the
valuation ring of a unique normalized place of the base function field.
The pullback identifies the maximal ideals and embeds the residue fields.
-/

@[expose] public section

namespace MaximalLinearCombinations.Weil.Place

section Constants

variable (E : Type*) {F L : Type*} [Field E] [Field F] [Field L]
  [Algebra E F] [Algebra E L] [Algebra F L] [IsScalarTower E F L]

/-- A place trivial on the larger constant field is also trivial on the smaller one. -/
def restrictConstants (Q : Place F L) : Place E L where
  v := Q.v
  surjective := Q.surjective
  trivial_on a ha := by
    rw [IsScalarTower.algebraMap_apply E F L]
    exact Q.trivial_on _ ((map_ne_zero _).mpr ha)

end Constants

variable {E K L : Type*} [Field E] [Field K] [Field L]
  [Algebra E K] [Algebra E L] [Algebra K L]

/-- If the valuation ring downstairs is the pullback of the one upstairs,
the same holds for the maximal ideals. -/
theorem v_lt_one_iff_of_v_le_one_iff {P : Place E K} {Q : Place E L}
    (h : ∀ x : K, P.v x ≤ 1 ↔ Q.v (algebraMap K L x) ≤ 1) (x : K) :
    P.v x < 1 ↔ Q.v (algebraMap K L x) < 1 := by
  by_cases hx : x = 0
  · simp [hx]
  have hx' : algebraMap K L x ≠ 0 := (map_ne_zero _).mpr hx
  have hi := h x⁻¹
  rw [map_inv₀ P.v, map_inv₀ (algebraMap K L), map_inv₀ Q.v,
    inv_le_one₀ (P.v_pos hx), inv_le_one₀ (Q.v_pos hx')] at hi
  simpa only [not_le] using not_congr hi

variable [IsScalarTower E K L]

section Algebraic

variable [Algebra.IsAlgebraic K L]

/-- The pullback of the upstairs valuation ring is the valuation ring of a base place. -/
theorem exists_restrict (Q : Place E L) (hK : IsFunctionField E K) :
    ∃ P : Place E K, ∀ x : K, P.v x ≤ 1 ↔ Q.v (algebraMap K L x) ≤ 1 := by
  let O := Q.v.valuationSubring.comap (algebraMap K L)
  have hE (a : E) : algebraMap E K a ∈ O := by
    change Q.v (algebraMap K L (algebraMap E K a)) ≤ 1
    rw [← IsScalarTower.algebraMap_apply E K L]
    exact Q.v_algebraMap_le_one a
  obtain ⟨t, ht0, htord⟩ := Q.exists_ord_eq_one
  have ht : Q.v t < 1 := (Q.v_lt_one_iff ht0).mpr (htord.symm ▸ one_pos)
  obtain ⟨n, z, hn, _, hz⟩ := Q.v.exists_map_pow_eq_map_algebraMap_of_isAlgebraic
    (Algebra.IsAlgebraic.isAlgebraic t : IsAlgebraic K t)
  have hz0 : z ≠ 0 := by
    rintro rfl
    simp [pow_ne_zero n (Q.v_ne_zero ht0)] at hz
  have hzlt : Q.v (algebraMap K L z) < 1 := by
    rw [← hz]
    exact pow_lt_one₀ zero_le ht hn.ne'
  have hzmem : z ∈ O.nonunits := by
    rw [ValuationSubring.mem_nonunits_iff_or]
    right
    change ¬ Q.v (algebraMap K L z⁻¹) ≤ 1
    rw [map_inv₀, map_inv₀, inv_le_one₀ (Q.v_pos ((map_ne_zero _).mpr hz0))]
    exact not_le.mpr hzlt
  obtain ⟨P, hP⟩ := exists_place_of_valuationSubring hK O hE hz0 hzmem
  exact ⟨P, fun x => (hP x).1⟩

/-- The normalized place on the base function field induced by an upstairs place. -/
noncomputable def restrict (Q : Place E L) (hK : IsFunctionField E K) : Place E K :=
  (Q.exists_restrict hK).choose

variable (Q : Place E L) (hK : IsFunctionField E K)

theorem restrict_v_le_one_iff (x : K) :
    (Q.restrict hK).v x ≤ 1 ↔ Q.v (algebraMap K L x) ≤ 1 :=
  (Q.exists_restrict hK).choose_spec x

theorem restrict_v_lt_one_iff (x : K) :
    (Q.restrict hK).v x < 1 ↔ Q.v (algebraMap K L x) < 1 :=
  v_lt_one_iff_of_v_le_one_iff (Q.restrict_v_le_one_iff hK) x

theorem eq_restrict_of_v_le_one_iff (P : Place E K)
    (h : ∀ x : K, P.v x ≤ 1 ↔ Q.v (algebraMap K L x) ≤ 1) : P = Q.restrict hK :=
  eq_of_le fun x hx => (Q.restrict_v_le_one_iff hK x).mpr ((h x).mp hx)

end Algebraic

end MaximalLinearCombinations.Weil.Place
