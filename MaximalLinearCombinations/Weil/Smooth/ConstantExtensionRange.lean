module

public import MaximalLinearCombinations.Weil.Smooth.ConstantExtension
public import Mathlib.FieldTheory.Galois.Basic

/-!
# Realizing a constant extension inside a common field

The constant extension `E' ⊗[E] K` of a function field embeds in any field `L` that
contains the enlarged constants `E'` and an image of `K`.  Its image is a function field
over `E'`, and it contains `E'(x)` for every `x ∈ K`, so it is an intermediate field of
`L / E'(x)`.
-/

@[expose] public section

open IntermediateField
open scoped TensorProduct

namespace MaximalLinearCombinations.Weil.IsFunctionField

section

variable {E K L : Type*} [Field E] [Field K] [Field L] [Algebra E K] [Algebra E L]

/-- The function-field property is invariant under equivalence over the constants. -/
theorem of_algEquiv (hK : IsFunctionField E K) (e : K ≃ₐ[E] L) : IsFunctionField E L := by
  refine ⟨?_, ?_⟩
  · obtain ⟨x, hx, hfinite⟩ := hK.exists_transcendental
    have hmap : E⟮x⟯.map e.toAlgHom = E⟮e x⟯ := by
      rw [adjoin_map, Set.image_singleton]
      rfl
    let e₀ := (E⟮x⟯.equivMap e.toAlgHom).trans (IntermediateField.equivOfEq hmap)
    have hcomm : (algebraMap E⟮e x⟯ L).comp e₀.toRingHom =
        e.toRingHom.comp (algebraMap E⟮x⟯ K) := by
      ext z
      rfl
    exact ⟨e x, fun hy => hx ((isAlgebraic_algHom_iff e.toAlgHom e.injective).mp hy),
      Module.Finite.of_equiv_equiv e₀.toRingEquiv e.toRingEquiv hcomm⟩
  · intro y hy
    obtain ⟨a, ha⟩ := hK.algebraic_mem_range (e.symm y)
      ((isAlgebraic_algHom_iff e.symm.toAlgHom e.symm.injective).mpr hy)
    refine ⟨a, ?_⟩
    calc
      algebraMap E L a = e (algebraMap E K a) := (e.commutes a).symm
      _ = y := (congrArg e ha).trans (e.apply_symm_apply y)

end

variable {E E' K L : Type*} [Field E] [Field E'] [Field K] [Field L]
    [Algebra E E'] [Algebra E K] [Algebra E L] [Algebra E' L] [IsScalarTower E E' L]
    [Finite E] [FiniteDimensional E E']

/-- The image of the constant extension in a field containing both factors. -/
noncomputable def constantExtensionRange (hK : IsFunctionField E K) (j : K →ₐ[E] L) :
    IntermediateField E' L :=
  letI := hK.constantExtensionField (E' := E')
  (AlgHom.liftEquiv E E' K L j).fieldRange

/-- The tensor field is isomorphic to its image in the common field. -/
noncomputable def constantExtensionRangeEquiv (hK : IsFunctionField E K) (j : K →ₐ[E] L) :
    letI := hK.constantExtensionField (E' := E')
    (E' ⊗[E] K) ≃ₐ[E'] hK.constantExtensionRange (E' := E') j :=
  letI := hK.constantExtensionField (E' := E')
  AlgEquiv.ofInjectiveField (AlgHom.liftEquiv E E' K L j)

/-- The image inside the common field is a function field over the enlarged constants. -/
theorem constantExtensionRange_isFunctionField (hK : IsFunctionField E K) (j : K →ₐ[E] L) :
    IsFunctionField E' (hK.constantExtensionRange (E' := E') j) := by
  let := hK.constantExtensionField (E' := E')
  exact (hK.constantExtension (E' := E')).of_algEquiv (hK.constantExtensionRangeEquiv j)

theorem mem_constantExtensionRange (hK : IsFunctionField E K) (j : K →ₐ[E] L) (x : K) :
    j x ∈ hK.constantExtensionRange (E' := E') j := by
  let := hK.constantExtensionField (E' := E')
  exact ⟨(1 : E') ⊗ₜ[E] x, by simp⟩

/-- The compositum contains the coordinate field over the enlarged constants. -/
theorem adjoin_simple_le_constantExtensionRange (hK : IsFunctionField E K) (j : K →ₐ[E] L)
    (x : K) : E'⟮j x⟯ ≤ hK.constantExtensionRange (E' := E') j :=
  adjoin_simple_le_iff.mpr (hK.mem_constantExtensionRange (E' := E') j x)

/-- The constant extension viewed as an intermediate field over the rational base. -/
noncomputable def constantExtensionIntermediateField (hK : IsFunctionField E K)
    (j : K →ₐ[E] L) (x : K) : IntermediateField E'⟮j x⟯ L :=
  IntermediateField.extendScalars (hK.adjoin_simple_le_constantExtensionRange (E' := E') j x)

end MaximalLinearCombinations.Weil.IsFunctionField
