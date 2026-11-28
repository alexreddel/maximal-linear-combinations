module

public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.RingTheory.TensorProduct.Free
public import Mathlib.RingTheory.Unramified.Dedekind

/-!
# Extending the constants of a Dedekind domain

Tensoring with a finite extension of a finite constant field gives a finite free,
formally unramified algebra. If the corresponding tensor product of fraction fields is
a field, then it is the fraction field of this algebra, and the algebra is Dedekind.
-/

@[expose] public section

open scoped TensorProduct
open nonZeroDivisors

namespace MaximalLinearCombinations.Weil.ConstantExtension

attribute [local instance] Algebra.TensorProduct.rightAlgebra

variable {E E' A K : Type*} [Field E] [Field E'] [CommRing A] [CommRing K]
  [Algebra E E'] [Algebra E A] [Algebra E K] [Algebra A K] [IsScalarTower E A K]

/-- The canonical algebra on `E' ⊗[E] K` over `E' ⊗[E] A`, induced by `A → K`. -/
noncomputable abbrev tensorAlgebra (E' A K : Type*) [Field E'] [CommRing A] [CommRing K]
    [Algebra E E'] [Algebra E A] [Algebra E K] [Algebra A K] [IsScalarTower E A K] :
    Algebra (E' ⊗[E] A) (E' ⊗[E] K) :=
  (Algebra.TensorProduct.map (AlgHom.id E E') (IsScalarTower.toAlgHom E A K)).toAlgebra

/-- The algebra on `E' ⊗[E] K` over `A` obtained by composing the two right-hand maps. -/
noncomputable abbrev baseAlgebra (E' A K : Type*) [Field E'] [CommRing A] [CommRing K]
    [Algebra E E'] [Algebra E K] [Algebra A K] :
    Algebra A (E' ⊗[E] K) :=
  ((algebraMap K (E' ⊗[E] K)).comp (algebraMap A K)).toAlgebra

attribute [local instance] tensorAlgebra

@[simp]
theorem algebraMap_tmul (b : E') (a : A) :
    algebraMap (E' ⊗[E] A) (E' ⊗[E] K) (b ⊗ₜ[E] a) = b ⊗ₜ[E] algebraMap A K a :=
  rfl

theorem isScalarTower_constants : IsScalarTower E' (E' ⊗[E] A) (E' ⊗[E] K) :=
  IsScalarTower.of_algebraMap_eq fun b => by
    change (b ⊗ₜ[E] (1 : K)) =
      algebraMap (E' ⊗[E] A) (E' ⊗[E] K) (b ⊗ₜ[E] (1 : A))
    rw [algebraMap_tmul, map_one]

theorem isScalarTower_base_tensor :
    letI := baseAlgebra (E := E) E' A K
    IsScalarTower A (E' ⊗[E] A) (E' ⊗[E] K) := by
  let : Algebra A (E' ⊗[E] K) := baseAlgebra (E := E) E' A K
  exact IsScalarTower.of_algebraMap_eq' rfl

omit [Algebra E A] [IsScalarTower E A K] in
theorem isScalarTower_base_fraction :
    letI := baseAlgebra (E := E) E' A K
    IsScalarTower A K (E' ⊗[E] K) := by
  let : Algebra A (E' ⊗[E] K) := baseAlgebra (E := E) E' A K
  exact IsScalarTower.of_algebraMap_eq' rfl

/-- The tensor product is free over the right-hand factor. -/
theorem moduleFree : Module.Free A (E' ⊗[E] A) :=
  Module.Free.of_equiv (Algebra.TensorProduct.commRight E A E').toLinearEquiv

/-- A finite extension of constants makes the tensor product finite over the right-hand
factor. -/
theorem moduleFinite [FiniteDimensional E E'] : Module.Finite A (E' ⊗[E] A) :=
  Module.Finite.equiv (Algebra.TensorProduct.commRight E A E').toLinearEquiv

/-- The extension is formally unramified by base change of the separable field extension. -/
theorem formallyUnramified [Algebra.IsSeparable E E'] :
    Algebra.FormallyUnramified A (E' ⊗[E] A) := by
  let : Algebra.FormallyUnramified E E' := Algebra.FormallyUnramified.of_isSeparable E E'
  exact Algebra.FormallyUnramified.of_equiv (Algebra.TensorProduct.commRight E A E')

/-- The canonical map of tensor products is injective when the map of right factors is
injective, by flatness over the base field. -/
theorem algebraMap_injective (h : Function.Injective (algebraMap A K)) :
    Function.Injective (algebraMap (E' ⊗[E] A) (E' ⊗[E] K)) :=
  Module.Flat.lTensor_preserves_injective_linearMap (M := E')
    (IsScalarTower.toAlgHom E A K).toLinearMap h

/-- Localization of the right factor commutes with extending the constants. -/
theorem isLocalization (M : Submonoid A) [IsLocalization M K] :
    IsLocalization (M.map (Algebra.TensorProduct.includeRight (R := E) (A := E')))
      (E' ⊗[E] K) := by
  let : IsScalarTower E' (E' ⊗[E] A) (E' ⊗[E] K) := isScalarTower_constants
  exact IsLocalization.tensorProduct_tensorProduct_right E E' M K
    (RingHom.ext fun a => algebraMap_tmul (1 : E') a)

/-- The tensor product of the base ring with the new constants is a domain whenever
the corresponding tensor product of fraction fields is a field. -/
theorem isDomain [IsFractionRing A K] (hK : IsField (E' ⊗[E] K)) :
    IsDomain (E' ⊗[E] A) := by
  let : Field (E' ⊗[E] K) := hK.toField
  exact Function.Injective.isDomain (algebraMap (E' ⊗[E] A) (E' ⊗[E] K))
    (algebraMap_injective (IsFractionRing.injective A K))

/-- Under the canonical map, the scalar extension of the fraction field is the fraction
field of the scalar extension of the base ring. -/
theorem isFractionRing [IsFractionRing A K] (hK : IsField (E' ⊗[E] K)) :
    IsFractionRing (E' ⊗[E] A) (E' ⊗[E] K) := by
  let : Field (E' ⊗[E] K) := hK.toField
  let : IsDomain (E' ⊗[E] A) := isDomain hK
  let M := (A⁰).map (Algebra.TensorProduct.includeRight (R := E) (A := E'))
  let : IsLocalization M (E' ⊗[E] K) := isLocalization (A⁰)
  exact IsFractionRing.of_semifield_isLocalization M (E' ⊗[E] K)

/-- Extending the constants of a Dedekind domain over a finite field gives a Dedekind
domain if the corresponding tensor product of fraction fields is a field. -/
theorem isDedekindDomain [Finite E] [FiniteDimensional E E'] [IsDedekindDomain A]
    [IsFractionRing A K] (hK : IsField (E' ⊗[E] K)) : IsDedekindDomain (E' ⊗[E] A) := by
  let : Module.Finite A (E' ⊗[E] A) := moduleFinite
  let : Algebra.FormallyUnramified A (E' ⊗[E] A) := formallyUnramified
  let : IsDomain (E' ⊗[E] A) := isDomain hK
  exact IsDedekindDomain.of_formallyUnramified A (E' ⊗[E] A)

end MaximalLinearCombinations.Weil.ConstantExtension
