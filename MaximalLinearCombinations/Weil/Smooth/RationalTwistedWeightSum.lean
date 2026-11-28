module

public import MaximalLinearCombinations.Weil.Smooth.RationalPlaceWeight
public import MaximalLinearCombinations.Weil.Smooth.RationalSubfield
public import MaximalLinearCombinations.Weil.Smooth.TwistedWeightSum

/-!
# Total twisted weight over a rational base

The affine rational places of degree dividing the exponent have total weight
`q^r`. Removing a fixed finite set loses at most its total degree.
-/

@[expose] public section

open IntermediateField

namespace MaximalLinearCombinations.Weil

variable {F L : Type*} [Field F] [Fintype F] [Field L] [Algebra F L]

/-- Summing exact local fibers over the good rational places gives the
lower bound for the total twisted weight over the Galois group. -/
theorem exists_galois_twistedWeight_sum_ge (hL : IsFunctionField F L)
    {y : L} (hy : Transcendental F y) [FiniteDimensional F⟮y⟯ L]
    [Fintype (L ≃ₐ[F⟮y⟯] L)] {B : Set (Place F F⟮y⟯)} (hB : B.Finite)
    (hExact : ∀ r > 0, ∀ P : Place F F⟮y⟯, P ∉ B → P.deg ∣ r →
      (∑ g : L ≃ₐ[F⟮y⟯] L, ∑ᶠ Q ∈ {Q : Place F L |
        Q.restrict (isFunctionField_adjoin_simple hy) = P ∧
        Q ∈ twistedPlaces (g.restrictScalars F) r}, Q.deg) =
        Fintype.card (L ≃ₐ[F⟮y⟯] L) * P.deg) :
    ∃ R : ℕ, ∀ r > 0,
      Fintype.card (L ≃ₐ[F⟮y⟯] L) * (Fintype.card F ^ r - R) ≤
        ∑ g : L ≃ₐ[F⟮y⟯] L, twistedWeight (g.restrictScalars F) r := by
  classical
  let hK := isFunctionField_adjoin_simple hy
  have hy' : Transcendental F (algebraMap F⟮y⟯ L (AdjoinSimple.gen F y)) := hy
  obtain ⟨_, hsum⟩ := exists_twistedWeight_sum_bounds hK hL hy'
    (fun g : L ≃ₐ[F⟮y⟯] L => g) hB hExact
  refine ⟨∑ P ∈ hB.toFinset, P.deg, fun r hr => ?_⟩
  have hGood : Fintype.card F ^ r - (∑ P ∈ hB.toFinset, P.deg) ≤ goodPlaceWeight B r := by
    let D := (finite_places_deg_dvd hK hr).toFinset.filter fun P => P ∉ B
    have hD (P : Place F F⟮y⟯) : P ∈ D ↔ P ∉ B ∧ P.deg ∣ r := by
      simp [D, and_comm]
    obtain ⟨t, ht, hw⟩ := exists_finset_affine_rational_places_avoiding hy hB.toFinset hr
    have hsubset : t ⊆ D := fun P hp => by
      obtain ⟨_, hd, hb⟩ := ht P hp
      exact (hD P).mpr ⟨fun hP => hb (hB.mem_toFinset.mpr hP), hd⟩
    have htD := Finset.sum_le_sum_of_subset_of_nonneg (f := fun P => P.deg)
      hsubset (fun _ _ _ => Nat.zero_le _)
    rw [goodPlaceWeight_eq_sum D hD]
    omega
  exact (Nat.mul_le_mul_left _ hGood).trans (hsum r hr).1

end MaximalLinearCombinations.Weil
