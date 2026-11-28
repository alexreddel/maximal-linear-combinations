module

public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.IsGaloisGroup.Basic

/-!
# Integral closures in a tower of function fields

The integral closures of a chart in two extension fields form an algebra tower.
For finite separable extensions of a Dedekind chart the relative extension of
these closures is finite and flat, and the Galois action restricts to them.
-/

@[expose] public section

namespace MaximalLinearCombinations.Weil.CoverChart

variable (A K L : Type*) [CommRing A] [Field K] [Field L]
  [Algebra A K] [Algebra A L] [Algebra K L] [IsScalarTower A K L]

/-- The map of integral closures induced by inclusion of the ambient fields. -/
scoped instance algebra : Algebra (integralClosure A K) (integralClosure A L) :=
  (IsScalarTower.toAlgHom A K L).mapIntegralClosure.toRingHom.toAlgebra

scoped instance scalarTowerTop : IsScalarTower (integralClosure A K) (integralClosure A L) L :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

scoped instance isTorsionFree :
    Module.IsTorsionFree (integralClosure A K) (integralClosure A L) := by
  have h : FaithfulSMul (integralClosure A K) (integralClosure A L) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr fun _ _ h =>
      Subtype.ext ((algebraMap K L).injective (congrArg Subtype.val h))
  infer_instance

/-- The upper integral closure is also the integral closure of the lower one in the upper field. -/
scoped instance isIntegralClosure :
    IsIntegralClosure (integralClosure A L) (integralClosure A K) L :=
  IsIntegralClosure.tower_top (R := A)

variable (k : Type*) [Field k] [Algebra A k] [IsFractionRing A k]
  [Algebra k K] [IsScalarTower A k K] [IsDedekindDomain A]
  [FiniteDimensional k K] [Algebra.IsSeparable k K]

include k

/-- The relative extension of integral closures in a finite separable tower is finite. -/
theorem finite [FiniteDimensional K L] [Algebra.IsSeparable K L] :
    Module.Finite (integralClosure A K) (integralClosure A L) := by
  have hfrac := integralClosure.isFractionRing_of_finite_extension k K (A := A)
  have hdedekind := integralClosure.isDedekindDomain A k K
  exact IsIntegralClosure.finite (integralClosure A K) K L (integralClosure A L)

/-- The relative extension of integral closures over a Dedekind chart is flat. -/
theorem flat : Module.Flat (integralClosure A K) (integralClosure A L) := by
  have hdedekind := integralClosure.isDedekindDomain A k K
  infer_instance

end MaximalLinearCombinations.Weil.CoverChart
