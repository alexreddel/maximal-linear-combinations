module

public import Mathlib.RingTheory.DedekindDomain.Different
public import Mathlib.RingTheory.DedekindDomain.Factorization

/-!
# Finitely many ramified primes in a finite cover

For a finite separable extension of Dedekind domains, the ramified height-one
primes divide the nonzero different ideal. Both the ramified primes and their
centers on the base therefore form finite sets.
-/

@[expose] public section

namespace MaximalLinearCombinations.Weil

open IsDedekindDomain Module

attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

variable (A B : Type*) [CommRing A] [CommRing B] [IsDedekindDomain A]
  [IsDedekindDomain B] [Algebra A B] [IsTorsionFree A B] [Module.Finite A B]
  [Algebra.IsSeparable (FractionRing A) (FractionRing B)]

/-- The height-one primes where a finite separable extension ramifies form a finite set. -/
theorem finite_ramified_heightOneSpectrum :
    {Q : HeightOneSpectrum B | ¬ Algebra.IsUnramifiedAt A Q.asIdeal}.Finite := by
  refine (Ideal.finite_factors (I := differentIdeal A B)
    (differentIdeal_ne_bot (A := A) (B := B))).subset fun Q hQ => dvd_differentIdeal_iff.mpr hQ

/-- Only finitely many base ideals lie below a ramified height-one prime. -/
theorem finite_centers_of_ramified_heightOneSpectrum :
    {p : Ideal A | ∃ Q : HeightOneSpectrum B,
      Q.asIdeal.under A = p ∧ ¬ Algebra.IsUnramifiedAt A Q.asIdeal}.Finite := by
  refine ((finite_ramified_heightOneSpectrum A B).image
    (fun Q : HeightOneSpectrum B => Q.asIdeal.under A)).subset fun _ ⟨Q, hp, hQ⟩ => ⟨Q, hQ, hp⟩

end MaximalLinearCombinations.Weil
