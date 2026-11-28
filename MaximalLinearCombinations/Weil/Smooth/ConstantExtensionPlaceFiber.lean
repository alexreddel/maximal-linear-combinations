module

public import MaximalLinearCombinations.Weil.Smooth.ConstantExtension
public import MaximalLinearCombinations.Weil.Smooth.ConstantExtensionDedekind
public import MaximalLinearCombinations.Weil.Smooth.ConstantFiber
public import MaximalLinearCombinations.Weil.Smooth.PlaceFiberEquiv

/-!
# Degree-one places after extending the constants

The valuation ring of a base place gives a finite unramified model after extension of
constants. Its degree-one primes over the maximal ideal count the degree-one places
above the original place.
-/

@[expose] public section

open scoped TensorProduct

namespace MaximalLinearCombinations.Weil

attribute [local instance] Algebra.TensorProduct.rightAlgebra

variable {E E' K : Type*} [Field E] [Field E'] [Field K] [Algebra E E'] [Algebra E K]
  [Finite E] [FiniteDimensional E E']

/-- The degree-one places above a base place are finite. There are `P.deg` of them
if its degree divides the constant extension degree, and none otherwise. -/
theorem constantExtensionFiberCard (hK : IsFunctionField E K) (P : Place E K) :
    letI := hK.constantExtensionField (E' := E')
    Finite (DegreeOnePlacesOver P E' (E' ⊗[E] K)) ∧
      Nat.card (DegreeOnePlacesOver P E' (E' ⊗[E] K)) =
        if P.deg ∣ Module.finrank E E' then P.deg else 0 := by
  -- the valuation ring `A` of `P` and its constant extension `B = E' ⊗ A`, a Dedekind domain
  -- with fraction field `L = E' ⊗ K`, finite free and unramified over `A`
  let : Valuation.IsTrivialOn E P.v := ⟨P.trivial_on⟩
  let A := ↥P.v.valuationSubring
  let B := E' ⊗[E] A
  let L := E' ⊗[E] K
  let : Field L := hK.constantExtensionField (E' := E')
  let : Algebra B L := ConstantExtension.tensorAlgebra (E := E) E' A K
  let : Algebra A L := ConstantExtension.baseAlgebra (E := E) E' A K
  let : IsScalarTower A K L := ConstantExtension.isScalarTower_base_fraction
  let : IsScalarTower A B L := ConstantExtension.isScalarTower_base_tensor
  let : IsScalarTower E' B L := ConstantExtension.isScalarTower_constants
  have hL : IsField L := Field.toIsField L
  let : IsDedekindDomain B := ConstantExtension.isDedekindDomain (A := A) hL
  let : IsFractionRing B L := ConstantExtension.isFractionRing hL
  let : Module.Finite A B := ConstantExtension.moduleFinite
  let : Module.Free A B := ConstantExtension.moduleFree
  let : Algebra.FormallyUnramified A B := ConstantExtension.formallyUnramified
  let : Finite E' := Module.finite_of_finite E
  let p := IsLocalRing.maximalIdeal A
  let e : DegreeOnePlacesOver P E' L ≃ ConstantFiberPrime (E := E) E' p :=
    degreeOnePlacesOverEquivPrime (B := B) P
  let : Finite (ConstantFiberPrime (E := E) E' p) := finite_constantFiberPrime (E := E) p
  have hdeg : Module.finrank E (A ⧸ p) = P.deg := P.residueLinearEquiv.finrank_eq.symm
  refine ⟨Finite.of_equiv _ e.symm, ?_⟩
  rw [Nat.card_congr e, natCard_constantFiberPrime, hdeg]

end MaximalLinearCombinations.Weil
