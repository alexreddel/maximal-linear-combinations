module

public import MaximalLinearCombinations.Weil.Smooth.ConstantExtensionBasis
public import Mathlib.FieldTheory.Galois.Basic

/-!
# Galois extensions after extending constants

Automorphisms over the original coordinate field extend to automorphisms over the new
coordinate field. The lifted basis shows that the two extensions have the same degree.
-/

@[expose] public section

open IntermediateField
open scoped TensorProduct

namespace MaximalLinearCombinations.Weil

variable {E E' K : Type*} [Field E] [Field E'] [Field K] [Algebra E E'] [Algebra E K]

/-- An automorphism over the original coordinate field acts on the second tensor factor. -/
noncomputable def constantExtensionAut {x : K} (hfield : IsField (E' ⊗[E] K))
    (σ : K ≃ₐ[E⟮x⟯] K) :
    letI := hfield.toField
    (E' ⊗[E] K) ≃ₐ[E'⟮(1 : E') ⊗ₜ[E] x⟯] (E' ⊗[E] K) := by
  let := hfield.toField
  let L := E' ⊗[E] K
  let B := E'⟮(1 : E') ⊗ₜ[E] x⟯
  let t : L ≃ₐ[E'] L := Algebra.TensorProduct.congr .refl (σ.restrictScalars E)
  have hfix : t.toAlgHom.comp B.val = B.val := by
    apply adjoin_algHom_ext E'
    intro y hy
    rw [Set.mem_singleton_iff] at hy
    subst y
    change (1 : E') ⊗ₜ[E] σ x = (1 : E') ⊗ₜ[E] x
    rw [show σ x = x from σ.commutes ⟨x, mem_adjoin_simple_self E x⟩]
  exact { t.toRingEquiv with commutes' := DFunLike.congr_fun hfix }

/-- Extending the constants preserves distinct automorphisms. -/
theorem constantExtensionAut_injective {x : K} (hfield : IsField (E' ⊗[E] K)) :
    letI := hfield.toField
    Function.Injective (constantExtensionAut (x := x) hfield) := by
  let := hfield.toField
  intro σ τ h
  ext k
  apply Algebra.TensorProduct.includeRight_injective (R := E) (A := E') (B := K)
    (algebraMap E E').injective
  exact DFunLike.congr_fun h ((1 : E') ⊗ₜ[E] k)

/-- A finite Galois extension of the coordinate field remains Galois after extending the
constants to an algebraic extension whose tensor product with the original field is a field. -/
theorem isGalois_constantExtension [Algebra.IsAlgebraic E E'] (x : K)
    [FiniteDimensional E⟮x⟯ K] [IsGalois E⟮x⟯ K] (hfield : IsField (E' ⊗[E] K)) :
    letI := hfield.toField
    IsGalois E'⟮(1 : E') ⊗ₜ[E] x⟯ (E' ⊗[E] K) := by
  let := hfield.toField
  let L := E' ⊗[E] K
  let B := E'⟮(1 : E') ⊗ₜ[E] x⟯
  obtain ⟨b, _⟩ := exists_basis_constantExtension (Module.finBasis E⟮x⟯ K) hfield
  have : FiniteDimensional B L := b.finiteDimensional_of_finite
  have hdeg : Module.finrank B L = Module.finrank E⟮x⟯ K := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  apply IsGalois.of_card_aut_eq_finrank
  apply le_antisymm
  · simpa only [Nat.card_eq_fintype_card] using (AlgEquiv.card_le (F := B) (K := L))
  · rw [hdeg, ← IsGalois.card_aut_eq_finrank]
    exact Nat.card_le_card_of_injective _ (constantExtensionAut_injective hfield)

end MaximalLinearCombinations.Weil
