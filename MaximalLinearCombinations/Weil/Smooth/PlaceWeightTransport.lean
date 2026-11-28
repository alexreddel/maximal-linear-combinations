module

public import MaximalLinearCombinations.Weil.Smooth.PlaceTransport
public import MaximalLinearCombinations.Weil.Smooth.WeilFromLowerBound

/-!
# Transporting weighted place counts

The place equivalence induced by an algebra equivalence preserves the number of places of
each degree. In particular it preserves the counts that occur in the zeta function and their
asymptotic lower bound.
-/

@[expose] public section

namespace MaximalLinearCombinations.Weil

variable {E K L : Type*} [Field E] [Field K] [Field L] [Algebra E K] [Algebra E L]

/-- An algebra equivalence over the constants preserves every weighted place count. -/
theorem placeSum_algEquiv (e : K ≃ₐ[E] L) (n : ℕ) :
    placeSum (Place.deg (E := E) (K := K)) n =
      placeSum (Place.deg (E := E) (K := L)) n := by
  unfold placeSum
  refine Finset.sum_congr rfl fun d _ => congrArg (d * ·) ?_
  exact Set.ncard_congr' (Equiv.subtypeEquiv (Place.equivMapAlgEquiv e) fun P => by
    simp [Place.equivMapAlgEquiv])

/-- The lower-bound property for weighted place counts is invariant under an algebra
equivalence over the constants. -/
theorem placeCountLowerBound_iff_algEquiv [Fintype E] (e : K ≃ₐ[E] L) :
    PlaceCountLowerBound E K ↔ PlaceCountLowerBound E L := by
  unfold PlaceCountLowerBound
  simp only [placeSum_algEquiv e]

end MaximalLinearCombinations.Weil
