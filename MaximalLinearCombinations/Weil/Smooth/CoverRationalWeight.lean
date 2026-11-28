module

public import MaximalLinearCombinations.Weil.Smooth.CoverExceptionalPlaces
public import MaximalLinearCombinations.Weil.Smooth.CoverPlaceFiber
public import MaximalLinearCombinations.Weil.Smooth.RationalTwistedWeightSum
import MaximalLinearCombinations.Weil.Smooth.Independence

/-!
# Twisted weights over the rational subfield of a Galois cover

Every base place outside a finite set is regular on the affine coordinate and
unramified in the cover. The local twisted weights over such a place sum to
its degree times the order of the Galois group whenever its degree divides
the Frobenius exponent.
-/

@[expose] public section

namespace MaximalLinearCombinations.Weil

open IntermediateField IsDedekindDomain Polynomial
open scoped algebraAdjoinAdjoin

variable {F L : Type*} [Field F] [Fintype F] [Field L] [Algebra F L]
  {y : L} [FiniteDimensional F⟮y⟯ L] [IsGalois F⟮y⟯ L]

local notation "Coord" => Algebra.adjoin F (Set.singleton y)
local notation "NormCoord" => integralClosure Coord L

set_option synthInstance.maxHeartbeats 60000 in
-- Synthesizing the scalar towers of the chart rings requires extra heartbeats.
set_option maxHeartbeats 600000 in
-- Elaborating the chart rings and the associated adic valuations uses these towers.
open Classical in
/-- Away from a finite set of places of the rational subfield, the local
twisted degree sum is exact. -/
theorem exists_finite_exceptional_rational_twisted_fibers
    (hL : IsFunctionField F L) (hy : Transcendental F y) :
    ∃ S : Set (Place F F⟮y⟯), S.Finite ∧ ∀ (r : ℕ) (P : Place F F⟮y⟯),
      P ∉ S → P.deg ∣ r →
      (∑ σ : L ≃ₐ[F⟮y⟯] L, ∑ᶠ Q ∈ {Q : Place F L |
        Q.restrict (isFunctionField_adjoin_simple hy) = P ∧
          Q ∈ twistedPlaces (σ.restrictScalars F) r}, Q.deg) =
        Fintype.card (L ≃ₐ[F⟮y⟯] L) * P.deg := by
  let y₀ := AdjoinSimple.gen F y
  let hK := isFunctionField_adjoin_simple hy
  let : IsScalarTower Coord F⟮y⟯ L := .of_algebraMap_eq' rfl
  let : IsScalarTower Coord NormCoord L := .of_algebraMap_eq' rfl
  let : IsScalarTower F Coord F⟮y⟯ := .of_algebraMap_eq' rfl
  let : EuclideanDomain Coord := hy.euclideanDomainAdjoin
  let : IsDedekindDomain NormCoord := integralClosure.isDedekindDomain Coord F⟮y⟯ L
  let : IsFractionRing NormCoord L := integralClosure.isFractionRing_of_finite_extension F⟮y⟯ L
  let : Module.Finite Coord NormCoord := finite_normalizedCoordinateRing hy
  let : Module.IsTorsionFree Coord L := Subalgebra.instIsTorsionFree' Coord
  let : Module.IsTorsionFree Coord NormCoord := Subalgebra.instIsTorsionFree NormCoord
  obtain ⟨S, hS, hGood⟩ :=
    exists_finite_exceptional_cover_places (E := F) (K := F⟮y⟯) (L := L) Coord NormCoord hK y₀
  refine ⟨S, hS, fun r P hP hd => ?_⟩
  obtain ⟨hReg, hUnram⟩ := hGood P hP
  have hA (a : Coord) : P.v (algebraMap Coord F⟮y⟯ a) ≤ 1 := by
    obtain ⟨f, hf⟩ := Algebra.adjoin_mem_exists_aeval F y a.property
    have h : aeval y₀ f = algebraMap Coord F⟮y⟯ a := by
      apply Subtype.ext
      change algebraMap F⟮y⟯ L (aeval y₀ f) = (a : L)
      rw [← aeval_algebraMap_apply]
      exact hf
    rw [← h]
    exact valuation_aeval_le_one P.v P.trivial_on hReg f
  let p : HeightOneSpectrum Coord :=
    ⟨P.centerIdeal hA, inferInstance, centerIdeal_ne_bot_of_fraction_field P hA⟩
  have hp : Place.ofHeightOnePrime p = P := P.ofHeightOnePrime_centerIdeal_eq hA p.ne_bot
  have hq (q : p.asIdeal.primesOver NormCoord) : Algebra.IsUnramifiedAt Coord q.1 := by
    have : q.1.LiesOver p.asIdeal := q.2.2
    exact hUnram p hp (heightOnePrimeOver p q) (Ideal.over_def q.1 p.asIdeal).symm
  rw [← hp] at hd ⊢
  exact sum_twisted_place_fiber (B := NormCoord) hK hL p hq hd

open Classical in
/-- The total twisted weight over the Galois group is bounded below by the
rational place count times the group order, up to a fixed exceptional degree. -/
theorem exists_galois_twistedWeight_sum_ge_of_cover
    (hL : IsFunctionField F L) (hy : Transcendental F y) :
    ∃ R : ℕ, ∀ r > 0,
      Fintype.card (L ≃ₐ[F⟮y⟯] L) * (Fintype.card F ^ r - R) ≤
        ∑ σ : L ≃ₐ[F⟮y⟯] L, twistedWeight (σ.restrictScalars F) r := by
  obtain ⟨S, hS, hExact⟩ := exists_finite_exceptional_rational_twisted_fibers hL hy
  exact exists_galois_twistedWeight_sum_ge hL hy hS fun r _ => hExact r

end MaximalLinearCombinations.Weil
