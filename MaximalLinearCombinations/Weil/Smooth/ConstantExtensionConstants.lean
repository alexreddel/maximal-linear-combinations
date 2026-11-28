module

public import MaximalLinearCombinations.Weil.Smooth.ConstantExtensionField
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The constants of a finite constant extension

An algebraic element of the tensor extension generates a finite extension of the new
constant field. Tensoring that simple extension with the original field yields a field
that embeds into the tensor extension, so the simple extension has degree one.
-/

@[expose] public section

open IntermediateField Polynomial
open scoped TensorProduct

namespace MaximalLinearCombinations.Weil

variable {E K E' : Type*} [Field E] [Field K] [Field E']
  [Algebra E K] [Algebra E E']

/-- If monic irreducible polynomials over the finite field `E` remain irreducible over `K`,
then every element of `E' ⊗[E] K` algebraic over `E'` belongs to `E'`. -/
theorem algebraic_mem_range_tensorProduct_of_irreducible_map [Finite E] [FiniteDimensional E E']
    (hirr : ∀ p : E[X], p.Monic → Irreducible p →
      Irreducible (p.map (algebraMap E K)))
    (y : E' ⊗[E] K) (hy : IsAlgebraic E' y) :
    y ∈ Set.range (algebraMap E' (E' ⊗[E] K)) := by
  let tensorField : Field (E' ⊗[E] K) :=
    (isField_tensorProduct_of_irreducible_map hirr).toField
  let T := E'⟮y⟯
  have hfin : FiniteDimensional E' T := adjoin.finiteDimensional hy.isIntegral
  have hfin' : FiniteDimensional E T := FiniteDimensional.trans E E' T
  have hfield : IsField (K ⊗[E] T) :=
    (Algebra.TensorProduct.comm E K T).toMulEquiv.isField
      (isField_tensorProduct_of_irreducible_map hirr)
  let adjoinTensorField : Field (K ⊗[E] T) := hfield.toField
  let e := Algebra.TensorProduct.comm E E' K
  have htarget : Nontrivial (K ⊗[E] E') := e.symm.toEquiv.nontrivial
  let f : T →ₐ[E] K ⊗[E] E' := e.toAlgHom.comp (T.val.restrictScalars E)
  let g : K ⊗[E] T →ₐ[K] K ⊗[E] E' :=
    Algebra.TensorProduct.lift (Algebra.ofId K _) f (fun _ _ => Commute.all ..)
  have hdim := LinearMap.finrank_le_finrank_of_injective (f := g.toLinearMap) g.injective
  rw [Module.finrank_baseChange, Module.finrank_baseChange,
    ← Module.finrank_mul_finrank E E' T] at hdim
  have hle : Module.finrank E' T ≤ 1 :=
    le_of_mul_le_mul_left (by simpa only [mul_one] using hdim) Module.finrank_pos
  have hone : Module.finrank E' T = 1 :=
    le_antisymm hle (Nat.succ_le_of_lt Module.finrank_pos)
  obtain ⟨c, hc⟩ := (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hone).surjective
    (AdjoinSimple.gen E' y)
  exact ⟨c, congrArg Subtype.val hc⟩

end MaximalLinearCombinations.Weil
