module

public import MaximalLinearCombinations.Weil.Smooth.PlaceRestriction

import MaximalLinearCombinations.Weil.Smooth.PoleDivisor

/-!
# Finiteness of the fibers of place restriction

Every place above a given place vanishes on the image of a uniformizer
downstairs. This gives finiteness even when the upstairs constants differ
from the downstairs constants.
-/

@[expose] public section

namespace MaximalLinearCombinations.Weil

variable {E F K L : Type*} [Field E] [Field F] [Field K] [Field L]
  [Algebra E F] [Algebra E K] [Algebra E L] [Algebra F L] [Algebra K L]
  [IsScalarTower E F L] [IsScalarTower E K L] [Algebra.IsAlgebraic K L]

/-- Only finitely many places of an algebraic extension restrict to a given place. -/
theorem finite_places_restrict_eq (hK : IsFunctionField E K) (hL : IsFunctionField F L)
    (P : Place E K) :
    {Q : Place F L | (Place.restrictConstants E Q).restrict hK = P}.Finite := by
  obtain ⟨t, ht0, htord⟩ := P.exists_ord_eq_one
  have ht : P.v t < 1 := (P.v_lt_one_iff ht0).mpr (htord.symm ▸ one_pos)
  have htL : algebraMap K L t ≠ 0 := (map_ne_zero _).mpr ht0
  refine (finite_zeros hL htL).subset ?_
  intro Q hQ
  change (Place.restrictConstants E Q).restrict hK = P at hQ
  exact ((Place.restrictConstants E Q).restrict_v_lt_one_iff hK t).mp (hQ.symm ▸ ht)

/-- The inverse image of a finite set of places under restriction is finite. -/
theorem finite_preimage_placeRestrict (hK : IsFunctionField E K) (hL : IsFunctionField F L)
    {s : Set (Place E K)} (hs : s.Finite) :
    ((fun Q : Place F L => (Place.restrictConstants E Q).restrict hK) ⁻¹' s).Finite := by
  refine (hs.biUnion fun P _ => finite_places_restrict_eq hK hL P).subset ?_
  intro Q hQ
  exact Set.mem_iUnion₂.mpr ⟨(Place.restrictConstants E Q).restrict hK, hQ, rfl⟩

end MaximalLinearCombinations.Weil
