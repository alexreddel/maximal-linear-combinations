module

public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Ramification
public import Mathlib.RingTheory.Unramified.Dedekind
public import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing

/-!
# Restricting unramified adic valuations

At a prime above a discrete valuation ring, a finite unramified extension
preserves the normalized valuation of every element of the base fraction field.
This applies to the local rings used in extending a function field's constants.
-/

@[expose] public section

open IsDedekindDomain

namespace MaximalLinearCombinations.Weil

variable {A B K L : Type*} [CommRing A] [CommRing B] [Field K] [Field L]
  [Algebra A B] [Module.IsTorsionFree A B] [Algebra A K] [IsFractionRing A K]
  [Algebra K L] [Algebra A L] [IsScalarTower A K L] [Algebra B L] [IsFractionRing B L]
  [IsScalarTower A B L]

/-- At an unramified prime, the normalized adic valuation restricts to the normalized
adic valuation at the prime below it. -/
theorem adicValuation_comap_eq_of_unramified [IsDedekindDomain A] [IsDedekindDomain B]
    [Algebra.EssFiniteType A B] (p : HeightOneSpectrum A) (q : HeightOneSpectrum B)
    [q.asIdeal.LiesOver p.asIdeal] [Algebra.IsUnramifiedAt A q.asIdeal] :
    (q.valuation L).comap (algebraMap K L) = p.valuation K := by
  ext x
  have he : q.asIdeal.ramificationIdx A = 1 := Ideal.ramificationIdx_eq_one _ _
  simpa only [Valuation.comap_apply, he, pow_one] using (p.valuation_liesOver L q x).symm

end MaximalLinearCombinations.Weil
