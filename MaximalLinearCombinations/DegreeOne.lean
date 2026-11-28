module

public import MaximalLinearCombinations.Factor
public import MaximalLinearCombinations.UpperBound

/-!
# Degree one

The degree-one case of the main theorem: every nonzero linear form is
geometrically irreducible, so the space of all linear forms is a good space of dimension three,
and this is the maximum.  This holds over every field.
-/

@[expose] public section

open MvPolynomial

namespace MaximalLinearCombinations

variable {k : Type*} [Field k]

/-- A nonzero linear form is geometrically irreducible. -/
theorem geomIrreducible_of_isHomogeneous_one {F : MvPolynomial (Fin 3) k}
    (hF : F.IsHomogeneous 1) (hF0 : F ≠ 0) : GeomIrreducible F :=
  irreducible_of_isHomogeneous_one (hF.map _)
    ((map_ne_zero_iff _ (map_injective _ (algebraMap k (AlgebraicClosure k)).injective)).mpr hF0)

/-- The space of all linear forms is a good space. -/
theorem isGoodSpace_homogeneousSubmodule_one :
    IsGoodSpace 1 (homogeneousSubmodule (Fin 3) k 1) :=
  ⟨le_rfl, fun _ hF hF0 => geomIrreducible_of_isHomogeneous_one hF hF0⟩

/-- **The main theorem in degree one**, over any field: the largest dimension of a good
space of degree one is three. -/
theorem mainStatement_one : MainStatement k 1 :=
  mainStatement_iff.mpr
    ⟨⟨_, isGoodSpace_homogeneousSubmodule_one, by
        rw [finrank_homogeneousSubmodule_fin_three]; decide⟩,
      fun _ hW => hW.finrank_le_maxDim le_rfl⟩

end MaximalLinearCombinations
