module

public import MaximalLinearCombinations.Weil.Smooth.ConstantExtension
public import MaximalLinearCombinations.Weil.Smooth.ConstantExtensionDedekind
public import MaximalLinearCombinations.Weil.Smooth.ConstantFiber
public import MaximalLinearCombinations.Weil.Smooth.PlaceFiberEquiv

/-!
# Making a place rational by extending constants

Extending constants to the finite residue field of a place produces a degree-one
place above it. Applying this to any place of a function field gives a fixed
finite extension on which the function field has a rational place.
-/

public section

open scoped TensorProduct
open IsDedekindDomain

namespace MaximalLinearCombinations.Weil

attribute [local instance] Algebra.TensorProduct.rightAlgebra

universe u v

variable {E : Type u} {K : Type v} [Field E] [Field K] [Algebra E K] [Finite E]

/-- A place of degree `d` has a degree-one place above it after a constant extension
of degree `d`. -/
theorem exists_constantExtension_degreeOnePlace_over (hK : IsFunctionField E K)
    (P : Place E K) :
    ∃ (F : Type v) (_ : Field F) (_ : Algebra E F) (_ : Finite F) (_ : FiniteDimensional E F),
      letI := hK.constantExtensionField (E' := F)
      Module.finrank E F = P.deg ∧ Nonempty (DegreeOnePlacesOver P F (F ⊗[E] K)) := by
  let : Valuation.IsTrivialOn E P.v := ⟨P.trivial_on⟩
  let O := P.v.valuationSubring
  let F := IsLocalRing.ResidueField O
  have : FiniteDimensional E P.Residue := P.finiteDimensional_residue hK
  have : FiniteDimensional E F := Module.Finite.equiv P.residueLinearEquiv
  have : Finite F := Module.finite_of_finite E
  refine ⟨F, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  let L := F ⊗[E] K
  let B := F ⊗[E] O
  let : Field L := hK.constantExtensionField (E' := F)
  let : Algebra B L := ConstantExtension.tensorAlgebra (E := E) F O K
  -- The local ring also acts on the residue field. Use its action through the
  -- right tensor factor when forming the local model.
  let algOB : Algebra O B := Algebra.TensorProduct.rightAlgebra
  let : Algebra O B := algOB
  let : SMul O B := algOB.toSMul
  let : Module O B := algOB.toModule
  let algOL : Algebra O L := ConstantExtension.baseAlgebra (E := E) F O K
  let : Algebra O L := algOL
  let : SMul O L := algOL.toSMul
  have hfield : IsField (F ⊗[E] K) := Field.toIsField L
  have : IsDedekindDomain B := ConstantExtension.isDedekindDomain (A := O) hfield
  have : IsFractionRing B L := ConstantExtension.isFractionRing (A := O) hfield
  have : Module.Free O B := ConstantExtension.moduleFree (E := E) (E' := F) (A := O)
  have : Module.Finite O B := ConstantExtension.moduleFinite (E := E) (E' := F) (A := O)
  have : Algebra.FormallyUnramified O B :=
    ConstantExtension.formallyUnramified (E := E) (E' := F) (A := O)
  have : IsScalarTower F B L := ConstantExtension.isScalarTower_constants (A := O) (K := K)
  have : IsScalarTower O B L :=
    ConstantExtension.isScalarTower_base_tensor (E := E) (E' := F) (A := O) (K := K)
  have : IsScalarTower O K L :=
    ConstantExtension.isScalarTower_base_fraction (E := E) (E' := F) (A := O) (K := K)
  let m := IsLocalRing.maximalIdeal O
  let q : ConstantFiberPrime (E := E) F m :=
    residueAlgHomEquivConstantFiberPrime m (AlgHom.id E F)
  let e := degreeOnePlacesOverEquivPrime (F := F) (L := L) (B := B) P
  exact ⟨P.residueLinearEquiv.finrank_eq.symm, ⟨e.symm q⟩⟩

/-- After some fixed finite extension of constants, a function field has a degree-one place. -/
theorem exists_constantExtension_degreeOnePlace (hK : IsFunctionField E K) :
    ∃ (F : Type v) (_ : Field F) (_ : Algebra E F) (_ : Finite F) (_ : FiniteDimensional E F),
      letI := hK.constantExtensionField (E' := F)
      Nonempty (degreeOnePlaces F (F ⊗[E] K)) := by
  obtain ⟨x, hx, _⟩ := hK.exists_transcendental
  obtain ⟨P, _⟩ := exists_place_one_lt hK hx
  obtain ⟨F, _, _, _, _, _, ⟨Q⟩⟩ := exists_constantExtension_degreeOnePlace_over hK P
  refine ⟨F, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  exact ⟨⟨Q.val, Q.property.1⟩⟩

end MaximalLinearCombinations.Weil
