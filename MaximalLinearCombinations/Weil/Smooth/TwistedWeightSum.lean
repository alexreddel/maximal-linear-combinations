module

public import MaximalLinearCombinations.Weil.Smooth.CoverLowerBound
public import MaximalLinearCombinations.Weil.Smooth.CoverLowerBoundSum
public import MaximalLinearCombinations.Weil.Smooth.PlaceRestrictionFiniteness
public import MaximalLinearCombinations.Weil.Smooth.ZetaCoefficients
public import Mathlib.FieldTheory.Galois.Basic

import MaximalLinearCombinations.Weil.Smooth.ResidueFrobeniusCriterion
import MaximalLinearCombinations.Weil.Smooth.WeilAssembly

/-!
# Global twisted weights with finitely many exceptional places

The exact local fiber count away from a fixed exceptional set gives global
bounds with an error independent of the Frobenius exponent. The finite
inverse image of the exceptional set supplies the error bound.
-/

@[expose] public section

namespace MaximalLinearCombinations.Weil

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

/-- The total weight of places whose degrees divide `r` outside `B`. -/
noncomputable def goodPlaceWeight (B : Set (Place F K)) (r : ℕ) : ℕ :=
  ∑ᶠ P ∈ {P : Place F K | P ∉ B ∧ P.deg ∣ r}, P.deg

/-- A finset listing the good places computes their total weight. -/
theorem goodPlaceWeight_eq_sum {B : Set (Place F K)} {r : ℕ} (D : Finset (Place F K))
    (hD : ∀ P, P ∈ D ↔ P ∉ B ∧ P.deg ∣ r) :
    goodPlaceWeight B r = ∑ P ∈ D, P.deg := by
  have hset : {P : Place F K | P ∉ B ∧ P.deg ∣ r} = (D : Set (Place F K)) :=
    Set.ext fun P => (hD P).symm
  rw [goodPlaceWeight, hset, finsum_mem_coe_finset]

/-- The total good weight is at most the weight of all places of degree dividing `r`. -/
theorem goodPlaceWeight_le_placeSum [Finite F] (hK : IsFunctionField F K)
    (B : Set (Place F K)) {r : ℕ} (hr : 0 < r) :
    goodPlaceWeight B r ≤ placeSum (Place.deg (E := F) (K := K)) r := by
  classical
  let h := finite_places_deg_dvd hK hr
  let D := h.toFinset.filter fun P => P ∉ B
  have hD (P : Place F K) : P ∈ D ↔ P ∉ B ∧ P.deg ∣ r := by
    simp [D, and_comm]
  rw [goodPlaceWeight_eq_sum D hD, placeSum_eq_sum_deg_dvd _ hr.ne' h]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun _ _ _ => Nat.zero_le _)

variable {L : Type*} [Field L] [Algebra F L] [Algebra K L]
  [IsScalarTower F K L] [Fintype F]

/-- Sum the local twisted weights for the good places. All remaining twisted
places lie in the fixed finite inverse image of `B`, which bounds the error
uniformly for every positive Frobenius exponent. -/
theorem exists_twistedWeight_sum_bounds {I : Type*} [Fintype I] [Algebra.IsAlgebraic K L]
    (hK : IsFunctionField F K) (hL : IsFunctionField F L)
    {y : K} (hy : Transcendental F (algebraMap K L y)) (σ : I → L ≃ₐ[K] L)
    {B : Set (Place F K)} (hB : B.Finite)
    (hExact : ∀ r > 0, ∀ P : Place F K, P ∉ B → P.deg ∣ r →
      (∑ i, ∑ᶠ Q ∈ {Q : Place F L | Q.restrict hK = P ∧
        Q ∈ twistedPlaces ((σ i).restrictScalars F) r}, Q.deg) = Fintype.card I * P.deg) :
    ∃ X : ℕ, ∀ r > 0,
      Fintype.card I * goodPlaceWeight B r ≤ ∑ i, twistedWeight ((σ i).restrictScalars F) r ∧
      (∑ i, twistedWeight ((σ i).restrictScalars F) r) ≤
        Fintype.card I * goodPlaceWeight B r + X := by
  classical
  let ρ (Q : Place F L) := Q.restrict hK
  have hSame (Q : Place F L) : Place.restrictConstants F Q = Q :=
    Place.eq_of_le fun _ h => h
  have hU : (ρ ⁻¹' B).Finite := by
    simpa only [ρ, hSame] using finite_preimage_placeRestrict hK hL hB
  refine ⟨Fintype.card I * ∑ Q ∈ hU.toFinset, Q.deg, fun r hr => ?_⟩
  let D := (finite_places_deg_dvd hK hr).toFinset.filter fun P => P ∉ B
  have hD (P : Place F K) : P ∈ D ↔ P ∉ B ∧ P.deg ∣ r := by
    simp [D, and_comm]
  let hS (i : I) := finite_twistedPlaces hL hy ((σ i).restrictScalars F)
    ((σ i).commutes y) hr.ne'
  let S (i : I) := (hS i).toFinset
  have hExact' (P : Place F K) (hP : P ∈ D) :
      (∑ i, ∑ Q ∈ (S i).filter (fun Q => ρ Q = P), Q.deg) = Fintype.card I * P.deg := by
    rw [← hExact r hr P ((hD P).mp hP).1 ((hD P).mp hP).2]
    apply Finset.sum_congr rfl
    intro i _
    have hset : ((S i).filter (fun Q => ρ Q = P) : Set (Place F L)) =
        {Q : Place F L | Q.restrict hK = P ∧ Q ∈ twistedPlaces ((σ i).restrictScalars F) r} := by
      ext Q
      simp [ρ, S, and_comm]
    rw [← hset, finsum_mem_coe_finset]
  have hOutside (i : I) (Q : Place F L) (hQ : Q ∈ S i) (hP : ρ Q ∉ D) :
      Q ∈ hU.toFinset := by
    have hTwist := mem_twistedPlaces.mp ((hS i).mem_toFinset.mp hQ)
    have hdvd : (ρ Q).deg ∣ r := by
      apply (ρ Q).deg_dvd_of_twisted_place hK Q
        (fun z => (Q.restrict_v_le_one_iff hK z).symm)
        (fun z => (Q.restrict_v_lt_one_iff hK z).symm) (σ i)
      intro z hz
      rw [Q.v.map_sub_swap]
      exact hTwist z hz
    apply hU.mem_toFinset.mpr
    by_contra hQB
    exact hP ((hD _).mpr ⟨hQB, hdvd⟩)
  simp_rw [goodPlaceWeight_eq_sum D hD, twistedWeight_eq_sum (hS _)]
  exact sum_weighted_fibers_bounds ρ Place.deg Place.deg S D hU.toFinset hExact' hOutside

/-- The upper bound for the twists in the subgroup fixing the intermediate field `M`,
in the indexing of the lower-bound argument. -/
theorem exists_fixingSubgroup_twistedWeight_sum_le (M : IntermediateField K L)
    [IsScalarTower F M L] [Algebra.IsAlgebraic M L]
    [Fintype (L ≃ₐ[M] L)] [Fintype M.fixingSubgroup]
    (hM : IsFunctionField F M) (hL : IsFunctionField F L)
    {y : M} (hy : Transcendental F (algebraMap M L y))
    {B : Set (Place F M)} (hB : B.Finite)
    (hExact : ∀ r > 0, ∀ P : Place F M, P ∉ B → P.deg ∣ r →
      (∑ σ : L ≃ₐ[M] L, ∑ᶠ Q ∈ {Q : Place F L | Q.restrict hM = P ∧
        Q ∈ twistedPlaces (σ.restrictScalars F) r}, Q.deg) =
        Fintype.card (L ≃ₐ[M] L) * P.deg) :
    ∃ X : ℕ, ∀ r > 0,
      (∑ σ : M.fixingSubgroup, twistedWeight (σ.val.restrictScalars F) r) ≤
        Fintype.card M.fixingSubgroup * placeSum (Place.deg (E := F) (K := M)) r + X := by
  obtain ⟨X, hX⟩ := exists_twistedWeight_sum_bounds hM hL hy id hB hExact
  let e := M.fixingSubgroupEquiv.toEquiv
  refine ⟨X, fun r hr => ?_⟩
  have hsum : (∑ σ : M.fixingSubgroup, twistedWeight (σ.val.restrictScalars F) r) =
      ∑ σ : L ≃ₐ[M] L, twistedWeight (σ.restrictScalars F) r :=
    e.sum_comp fun σ => twistedWeight (σ.restrictScalars F) r
  rw [hsum, Fintype.card_congr e]
  exact (hX r hr).2.trans (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (goodPlaceWeight_le_placeSum hM B hr)) X)

end MaximalLinearCombinations.Weil
