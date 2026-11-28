module

public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.RingTheory.AdjoinRoot

/-!
# The field structure of a finite constant extension

If monic irreducible polynomials over a finite field remain irreducible over an extension
field, then tensoring the extension field with a finite extension of the base gives a field.
-/

@[expose] public section

open IntermediateField Polynomial
open scoped TensorProduct

namespace MaximalLinearCombinations.Weil

variable {E K E' : Type*} [Field E] [Field K] [Field E']
  [Algebra E K] [Algebra E E']

/-- Preservation of monic irreducible polynomials over a finite field suffices for
the tensor product with any finite extension of that field to be a field. -/
theorem isField_tensorProduct_of_irreducible_map [Finite E] [FiniteDimensional E E']
    (hirr : ∀ p : E[X], p.Monic → Irreducible p →
      Irreducible (p.map (algebraMap E K))) :
    IsField (E' ⊗[E] K) := by
  obtain ⟨a, ha⟩ := Field.exists_primitive_element_of_finite_bot E E'
  let p := minpoly E a
  have hint : IsIntegral E a := IsIntegral.of_finite E a
  let e : AdjoinRoot p ≃ₐ[E] E' :=
    (adjoinRootEquivAdjoin E hint).trans ((equivOfEq ha).trans topEquiv)
  let q : (K ⊗[E] E)[X] :=
    p.map (Algebra.TensorProduct.includeRight (R := E) (A := K)).toRingHom
  let rid := Algebra.TensorProduct.rid E K K
  have hq : q.map rid.toRingHom = p.map (algebraMap E K) := by
    rw [show q = p.map _ from rfl, Polynomial.map_map]
    congr 1
    ext b
    change rid (1 ⊗ₜ[E] b) = algebraMap E K b
    simp [rid, Algebra.smul_def]
  let tensorEquiv : K ⊗[E] E' ≃ₐ[K] AdjoinRoot (p.map (algebraMap E K)) :=
    (Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[K] K) e.symm).trans
      ((AdjoinRoot.tensorAlgEquiv p q rfl).trans
        (AdjoinRoot.mapAlgEquiv rid q _ (by
          change Associated (q.map rid.toRingHom) _
          rw [hq])))
  let hmap : Fact (Irreducible (p.map (algebraMap E K))) :=
    ⟨hirr p (minpoly.monic hint) (minpoly.irreducible hint)⟩
  exact (Algebra.TensorProduct.comm E E' K).toMulEquiv.isField <|
    tensorEquiv.toMulEquiv.isField (Field.toIsField _)

end MaximalLinearCombinations.Weil
