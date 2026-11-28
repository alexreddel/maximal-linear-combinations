module

public import MaximalLinearCombinations.Weil.Smooth.ConstantExtensionConstants
public import MaximalLinearCombinations.Weil.Smooth.ConstantExtensionCoordinate
public import MaximalLinearCombinations.Weil.Smooth.ConstantIrreducible

/-!
# Finite extensions of the constant field

Extending the constants of a function field over a finite field gives a function field
over the new constants. The field structure extends the usual ring structure of the tensor
product.
-/

@[expose] public section

open scoped TensorProduct

namespace MaximalLinearCombinations.Weil

variable {E K E' : Type*} [Field E] [Field K] [Field E']
  [Algebra E K] [Algebra E E'] [Finite E] [FiniteDimensional E E']

/-- The field structure on the tensor product of a function field with a finite extension of
its constant field. -/
@[instance_reducible]
noncomputable def IsFunctionField.constantExtensionField (hK : IsFunctionField E K) :
    Field (E' ⊗[E] K) :=
  (isField_tensorProduct_of_irreducible_map fun _ => hK.irreducible_map_of_monic).toField

/-- A finite extension of constants preserves the function-field property. -/
theorem IsFunctionField.constantExtension (hK : IsFunctionField E K) :
    letI := hK.constantExtensionField (E' := E')
    IsFunctionField E' (E' ⊗[E] K) := by
  let := hK.constantExtensionField (E' := E')
  refine ⟨?_, algebraic_mem_range_tensorProduct_of_irreducible_map
    (fun _ => hK.irreducible_map_of_monic)⟩
  obtain ⟨x, hx, hfin⟩ := hK.exists_transcendental
  exact ⟨(1 : E') ⊗ₜ[E] x, transcendental_one_tmul hx,
    finiteDimensional_adjoin_one_tmul x
      (isField_tensorProduct_of_irreducible_map fun _ => hK.irreducible_map_of_monic)⟩

end MaximalLinearCombinations.Weil
