module

public import MaximalLinearCombinations.Weil.Smooth.PlaceCenter
public import MaximalLinearCombinations.Weil.Smooth.UnramifiedValuation
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

/-!
# The degree-one places over a fixed place

For a finite unramified Dedekind algebra over the valuation ring of a place,
extending that place is equivalent to choosing a prime above its maximal ideal.
The degree-one part of this correspondence identifies the fibers used to count
places after a finite extension of constants.
-/

public section

open IsDedekindDomain

namespace MaximalLinearCombinations.Weil

variable {E K : Type*} [Field E] [Field K] [Algebra E K]

/-- Degree-one places whose valuation rings restrict to the given base valuation ring. -/
abbrev DegreeOnePlacesOver (P : Place E K) (F L : Type*) [Field F] [Field L]
    [Algebra F L] [Algebra K L] :=
  {Q : Place F L // Q.deg = 1 ∧
    ∀ x : K, Q.v (algebraMap K L x) ≤ 1 ↔ P.v x ≤ 1}

/-- Degree-one maximal ideals contracting to the given base ideal. -/
abbrev DegreeOnePrimesOver (F B : Type*) {A : Type*} [Field F] [CommRing A] [CommRing B]
    [Algebra F B] [Algebra A B] (p : Ideal A) :=
  {q : Ideal B // (q.IsMaximal ∧ Module.finrank F (B ⧸ q) = 1) ∧
    q.comap (algebraMap A B) = p}

section LocalModel

variable {F L B : Type*} [Field F] [Field L] [CommRing B]
  [Algebra K L] [Algebra F L] [Algebra B L]

variable (P : Place E K)

private theorem v_lt_one_iff_of_above (Q : DegreeOnePlacesOver P F L) (x : K) :
    Q.val.v (algebraMap K L x) < 1 ↔ P.v x < 1 := by
  obtain rfl | hx := eq_or_ne x 0
  · simp
  have hQpos : 0 < Q.val.v (algebraMap K L x) :=
    Q.val.v_pos ((map_ne_zero (algebraMap K L)).mpr hx)
  have hPpos : 0 < P.v x := P.v_pos hx
  have hinv := Q.property.2 x⁻¹
  simp only [map_inv₀, inv_le_one₀ hQpos, inv_le_one₀ hPpos] at hinv
  simpa only [not_le] using not_congr hinv

variable [Algebra (↥P.v.valuationSubring) B] [Algebra (↥P.v.valuationSubring) L]
  [IsScalarTower (↥P.v.valuationSubring) K L]
  [IsScalarTower (↥P.v.valuationSubring) B L] [Module.Finite (↥P.v.valuationSubring) B]

private theorem regular_on_model (Q : DegreeOnePlacesOver P F L) :
    ∀ b : B, Q.val.v (algebraMap B L b) ≤ 1 := by
  intro b
  refine Q.val.v_algebraMap_le_one_of_isIntegral (A := (↥P.v.valuationSubring)) (B := B) ?_ b
  intro a
  rw [IsScalarTower.algebraMap_apply (↥P.v.valuationSubring) K L]
  exact (Q.property.2 (a : K)).mpr a.property

private theorem center_comap (Q : DegreeOnePlacesOver P F L) :
    (Q.val.centerIdeal (regular_on_model (B := B) P Q)).comap
      (algebraMap (↥P.v.valuationSubring) B) = IsLocalRing.maximalIdeal P.v.valuationSubring := by
  ext a
  rw [Ideal.mem_comap, Q.val.mem_centerIdeal_iff,
    ← IsScalarTower.algebraMap_apply (↥P.v.valuationSubring) B L,
    IsScalarTower.algebraMap_apply (↥P.v.valuationSubring) K L, v_lt_one_iff_of_above P Q]
  exact (Valuation.mem_maximalIdeal_iff K P.v).symm

variable [IsDedekindDomain B] [Module.IsTorsionFree (↥P.v.valuationSubring) B]

private theorem ne_bot_of_comap_maximal (q : Ideal B)
    (hq : q.comap (algebraMap (↥P.v.valuationSubring) B) =
      IsLocalRing.maximalIdeal P.v.valuationSubring) : q ≠ ⊥ := by
  have hi := FaithfulSMul.algebraMap_injective (↥P.v.valuationSubring) B
  rintro rfl
  change RingHom.ker (algebraMap (↥P.v.valuationSubring) B) =
    IsLocalRing.maximalIdeal P.v.valuationSubring at hq
  rw [(RingHom.injective_iff_ker_eq_bot _).mp hi] at hq
  exact (IsDiscreteValuationRing.maximalIdeal (↥P.v.valuationSubring)).ne_bot hq.symm

private noncomputable def centerPrime (Q : DegreeOnePlacesOver P F L) : HeightOneSpectrum B :=
  ⟨Q.val.centerIdeal (regular_on_model (B := B) P Q), inferInstance,
    ne_bot_of_comap_maximal P _ (center_comap P Q)⟩

variable [Algebra F B] [IsScalarTower F B L] [IsFractionRing B L]

private theorem of_centerPrime (Q : DegreeOnePlacesOver P F L) :
    Place.ofHeightOnePrime (centerPrime (B := B) P Q) = Q.val :=
  Q.val.ofHeightOnePrime_centerIdeal_eq
    (regular_on_model (B := B) P Q) (centerPrime (B := B) P Q).ne_bot

private def heightOnePrime
    (q : DegreeOnePrimesOver F B (IsLocalRing.maximalIdeal P.v.valuationSubring)) :
    HeightOneSpectrum B :=
  ⟨q.val, q.property.1.1.isPrime, ne_bot_of_comap_maximal P _ q.property.2⟩

variable [Algebra.FormallyUnramified (↥P.v.valuationSubring) B]

omit [Algebra F L] [IsScalarTower F B L] in
private theorem valuation_comap_eq
    (q : DegreeOnePrimesOver F B (IsLocalRing.maximalIdeal P.v.valuationSubring)) :
    ((heightOnePrime P q).valuation L).comap (algebraMap K L) = P.v := by
  let v := IsDiscreteValuationRing.maximalIdeal P.v.valuationSubring
  let w := heightOnePrime P q
  have : w.asIdeal.LiesOver v.asIdeal := ⟨q.property.2.symm⟩
  exact (adicValuation_comap_eq_of_unramified (K := K) (L := L) v w).trans
    P.valuation_maximalIdeal_valuationSubring

/-- The center identifies degree-one places above `P` with degree-one primes of the
unramified model above the maximal ideal of `P`. -/
noncomputable def degreeOnePlacesOverEquivPrime :
    DegreeOnePlacesOver P F L ≃
      DegreeOnePrimesOver F B (IsLocalRing.maximalIdeal P.v.valuationSubring) where
  toFun Q := by
    let q := centerPrime (B := B) P Q
    refine ⟨q.asIdeal, ⟨q.isMaximal, ?_⟩, center_comap P Q⟩
    exact (Place.deg_ofHeightOnePrime (E := F) (L := L) q).symm.trans
      ((congrArg Place.deg (of_centerPrime (B := B) P Q)).trans Q.property.1)
  invFun q := by
    let w := heightOnePrime P q
    refine ⟨Place.ofHeightOnePrime w, ?_, fun x => ?_⟩
    · exact (Place.deg_ofHeightOnePrime w).trans q.property.1.2
    · change ((w.valuation L).comap (algebraMap K L)) x ≤ 1 ↔ P.v x ≤ 1
      rw [valuation_comap_eq P q]
  left_inv Q := by
    apply Subtype.ext
    exact of_centerPrime (B := B) P Q
  right_inv q := by
    apply Subtype.ext
    exact Place.centerIdeal_ofHeightOnePrime (E := F) (L := L) (heightOnePrime P q)

end LocalModel

end MaximalLinearCombinations.Weil
