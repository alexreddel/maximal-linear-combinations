module

public import MaximalLinearCombinations.Weil.Smooth.TwistedWeightSum

import MaximalLinearCombinations.Weil.Smooth.CoverChartTower
import MaximalLinearCombinations.Weil.Smooth.CoverExceptionalPlaces
import MaximalLinearCombinations.Weil.Smooth.CoverPlaceFiber
import MaximalLinearCombinations.Weil.Smooth.Independence

/-!
# Twisted weights over an intermediate field

A common coordinate ring in the top field and its integral closures in
both fields give compatible affine models for the quotient cover.
-/

@[expose] public section

open IntermediateField IsDedekindDomain

namespace MaximalLinearCombinations.Weil

open scoped algebraAdjoinAdjoin CoverChart

variable {F K L : Type*} [Field F] [Field K] [Field L]
  [Algebra F K] [Algebra F L] [Algebra K L] [IsScalarTower F K L]

/-- Regularity on a coordinate in the intermediate field gives regularity
on the normalization of the common coordinate chart. -/
private theorem v_algebraMap_integralClosure_adjoin_le_one {y : L}
    [Algebra (Algebra.adjoin F ({y} : Set L)) K]
    [IsScalarTower (Algebra.adjoin F ({y} : Set L)) K L]
    (P : Place F K) {z : K} (hz : algebraMap K L z = y) (hreg : P.v z ≤ 1)
    (a : integralClosure (Algebra.adjoin F ({y} : Set L)) K) :
    P.v (algebraMap (integralClosure (Algebra.adjoin F ({y} : Set L)) K) K a) ≤ 1 := by
  apply P.v_algebraMap_le_one_of_isIntegral (A := Algebra.adjoin F ({y} : Set L)) _ a
  intro c
  obtain ⟨f, hf⟩ := Algebra.adjoin_mem_exists_aeval F y c.property
  have heq : Polynomial.aeval z f = algebraMap (Algebra.adjoin F ({y} : Set L)) K c := by
    apply (algebraMap K L).injective
    rw [← IsScalarTower.algebraMap_apply (Algebra.adjoin F ({y} : Set L)) K L]
    change IsScalarTower.toAlgHom F K L (Polynomial.aeval z f) = (c : L)
    rw [← Polynomial.aeval_algHom_apply]
    change Polynomial.aeval (algebraMap K L z) f = (c : L)
    rwa [hz]
  rw [← heq]
  exact valuation_aeval_le_one P.v P.trivial_on hreg f

set_option maxHeartbeats 800000 in
-- Elaborating the towers and comparing the two integral-closure models takes extra heartbeats.
set_option synthInstance.maxHeartbeats 60000 in
-- The common coefficient action on both integral closures needs a larger search budget.
open Classical in
/-- The twists fixing an intermediate field of a finite Galois cover have total
weight at most the subgroup order times the intermediate field's place count,
up to a fixed error from ramified places and poles. -/
theorem exists_twistedWeight_fixingSubgroup_le_of_cover [Fintype F] {y : L}
    (hy : Transcendental F y) [FiniteDimensional F⟮y⟯ L] [IsGalois F⟮y⟯ L]
    (M : IntermediateField F⟮y⟯ L) (hM : IsFunctionField F M) (hL : IsFunctionField F L) :
    ∃ X : ℕ, ∀ r > 0,
      (∑ σ : M.fixingSubgroup, twistedWeight (σ.val.restrictScalars F) r) ≤
        Fintype.card M.fixingSubgroup * placeSum (Place.deg (E := F) (K := M)) r + X := by
  let C := Algebra.adjoin F ({y} : Set L)
  let : Algebra C M := ((algebraMap F⟮y⟯ M).comp (algebraMap C F⟮y⟯)).toAlgebra
  let : IsScalarTower C F⟮y⟯ M := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower C M L := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower F C M := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower F M L := IsScalarTower.of_algebraMap_eq' rfl
  let A := integralClosure C M
  let B := integralClosure C L
  let : EuclideanDomain C := hy.euclideanDomainAdjoin
  let : IsDedekindDomain A := integralClosure.isDedekindDomain C F⟮y⟯ M
  let : IsDedekindDomain B := integralClosure.isDedekindDomain C F⟮y⟯ L
  let : IsFractionRing A M := integralClosure.isFractionRing_of_finite_extension F⟮y⟯ M
  let : IsFractionRing B L := integralClosure.isFractionRing_of_finite_extension F⟮y⟯ L
  let : Module.Finite A B := CoverChart.finite C M L F⟮y⟯
  let : Module.Flat A B := CoverChart.flat C M L F⟮y⟯
  let : IsScalarTower F A B := IsScalarTower.of_algebraMap_eq' rfl
  let z : M := algebraMap F⟮y⟯ M (AdjoinSimple.gen F y)
  have hz : algebraMap M L z = y := rfl
  have hzT : Transcendental F (algebraMap M L z) := hz.symm ▸ hy
  obtain ⟨S, hfin, hS⟩ := exists_finite_exceptional_cover_places (L := L) A B hM z
  refine exists_fixingSubgroup_twistedWeight_sum_le M hM hL hzT hfin ?_
  intro r _ P hP hd
  have hreg (a : A) : P.v (algebraMap A M a) ≤ 1 :=
    v_algebraMap_integralClosure_adjoin_le_one P hz (hS P hP).1 a
  let p : HeightOneSpectrum A :=
    ⟨P.centerIdeal hreg, inferInstance, centerIdeal_ne_bot_of_fraction_field P hreg⟩
  have hp : Place.ofHeightOnePrime p = P := P.ofHeightOnePrime_centerIdeal_eq hreg p.ne_bot
  have hunram (q : p.asIdeal.primesOver B) : Algebra.IsUnramifiedAt A q.1 :=
    (hS P hP).2 p hp (heightOnePrimeOver p q) q.2.2.over.symm
  rw [← hp] at hd ⊢
  exact sum_twisted_place_fiber (L := L) hM hL p hunram hd

end MaximalLinearCombinations.Weil
