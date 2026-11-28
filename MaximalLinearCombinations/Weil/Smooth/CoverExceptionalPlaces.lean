module

public import MaximalLinearCombinations.Weil.Smooth.FiniteRamification
public import MaximalLinearCombinations.Weil.Smooth.PlaceCenter
public import MaximalLinearCombinations.Weil.Smooth.PoleDivisor

/-!
# Exceptional places of a finite separable cover

For compatible Dedekind models of a finite separable extension of function
fields, the centers of ramification give finitely many base places. Excluding
these places and the poles of a coordinate gives the good places for an
affine chart.
-/

@[expose] public section

namespace MaximalLinearCombinations.Weil

open IsDedekindDomain nonZeroDivisors

attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

variable (A B : Type*) {E K L : Type*}
  [Field E] [Field K] [Field L] [Algebra E K]
  [CommRing A] [CommRing B] [IsDedekindDomain A] [IsDedekindDomain B]
  [Algebra E A] [Algebra A K] [IsScalarTower E A K] [IsFractionRing A K]
  [Algebra A B] [Algebra A L] [Algebra K L] [Algebra B L]
  [IsScalarTower A K L] [IsScalarTower A B L] [IsFractionRing B L]
  [Module.IsTorsionFree A B] [Module.Finite A B] [Algebra.IsSeparable K L]

include L

/-- The base places associated to centers of ramification on a Dedekind model form a finite set. -/
theorem finite_ramified_base_places :
    {P : Place E K | ∃ p : HeightOneSpectrum A, Place.ofHeightOnePrime p = P ∧
      ∃ q : HeightOneSpectrum B, q.asIdeal.under A = p.asIdeal ∧
        ¬ Algebra.IsUnramifiedAt A q.asIdeal}.Finite := by
  have hcomm : RingHom.comp (algebraMap (FractionRing A) (FractionRing B))
      ↑(FractionRing.algEquiv A K).symm.toRingEquiv =
        RingHom.comp ↑(FractionRing.algEquiv B L).symm.toRingEquiv (algebraMap K L) := by
    apply IsLocalization.ringHom_ext A⁰
    ext
    simp only [RingHom.coe_comp, RingHom.coe_coe, AlgEquiv.coe_toRingEquiv,
      Function.comp_apply, AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply]
    rw [IsScalarTower.algebraMap_apply A B L, AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply]
  have : Algebra.IsSeparable (FractionRing A) (FractionRing B) :=
    Algebra.IsSeparable.of_equiv_equiv _ _ hcomm
  have hp : {p : HeightOneSpectrum A | ∃ q : HeightOneSpectrum B,
      q.asIdeal.under A = p.asIdeal ∧ ¬ Algebra.IsUnramifiedAt A q.asIdeal}.Finite :=
    (finite_centers_of_ramified_heightOneSpectrum A B).preimage
      HeightOneSpectrum.asIdeal_injective.injOn
  refine (hp.image (Place.ofHeightOnePrime (E := E) (L := K))).subset ?_
  rintro P ⟨p, hp, hq⟩
  exact ⟨p, hq, hp⟩

/-- The poles of a coordinate and the adic places at ramified centers form a finite set. -/
theorem finite_exceptional_cover_places (hK : IsFunctionField E K) (y : K) :
    {P : Place E K | 1 < P.v y ∨
      ∃ p : HeightOneSpectrum A, Place.ofHeightOnePrime p = P ∧
        ∃ q : HeightOneSpectrum B, q.asIdeal.under A = p.asIdeal ∧
          ¬ Algebra.IsUnramifiedAt A q.asIdeal}.Finite :=
  (finite_poles hK y).union (finite_ramified_base_places (L := L) A B)

/-- There is a finite exceptional set outside which the coordinate is regular and every
height-one prime over a center of the place is unramified. -/
theorem exists_finite_exceptional_cover_places (hK : IsFunctionField E K) (y : K) :
    ∃ S : Set (Place E K), S.Finite ∧ ∀ P ∉ S, P.v y ≤ 1 ∧
      ∀ (p : HeightOneSpectrum A), Place.ofHeightOnePrime p = P →
        ∀ (q : HeightOneSpectrum B), q.asIdeal.under A = p.asIdeal →
          Algebra.IsUnramifiedAt A q.asIdeal := by
  refine ⟨_, finite_exceptional_cover_places (L := L) A B hK y, fun P hP =>
    ⟨le_of_not_gt fun hy => hP (Or.inl hy), fun p hp q hq => ?_⟩⟩
  by_contra hram
  exact hP (Or.inr ⟨p, hp, q, hq, hram⟩)

end MaximalLinearCombinations.Weil
