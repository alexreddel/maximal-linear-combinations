module

public import MaximalLinearCombinations.Weil.Interface
public import MaximalLinearCombinations.Weil.Smooth.ZetaEndgame
public import MaximalLinearCombinations.Weil.Smooth.ZetaNumerator
public import MaximalLinearCombinations.Weil.Smooth.WeilAssembly
public import MaximalLinearCombinations.Weil.Smooth.RiemannRochIndex
public import MaximalLinearCombinations.Weil.Smooth.RationalPlaceFiniteness
public import MaximalLinearCombinations.Weil.Smooth.DivisorClasses
public import MaximalLinearCombinations.Weil.Smooth.CanonicalDivisor

/-!
# The Weil bound from the lower half of the point-count estimate

Write `N_r = ∑_{d ∣ r} d B_d` (`placeSum Place.deg r`), where `B_d` is the number of places of
degree `d`; it is the number of places of degree one after extending the constants to `𝔽_{q^r}`.
The zeta-function route (`weil_of_zeta`) needs a two-sided estimate
`|N_r - (q ^ r + 1)| ≤ C √q ^ r` along an arithmetic progression of `r`.

The upper half holds along all large even `r` by Bombieri's argument
(`twoSided_of_lowerEstimate` combines it with a lower estimate).  This file proves `WeilBound`
from the lower half, `PlaceCountLowerBound`, which comes from Bombieri's Galois-cover argument
(`WeilBound.lean`).  The zeta function is rational because the number `A_n` of effective divisors
of degree `n` satisfies `(q - 1) A_n = h (q ^ (n + 1 - g) - 1)` for large `n`
(`effectiveCount_formula` and Riemann–Roch).
-/

@[expose] public section

namespace MaximalLinearCombinations.Weil

/-! ### The lower half of the estimate -/

variable (E K : Type*) [Field E] [Fintype E] [Field K] [Algebra E K]

/-- The lower half of the point-count estimate: along some arithmetic progression of `r`,
`N_r ≥ q ^ r + 1 - C √q ^ r`. -/
def PlaceCountLowerBound : Prop :=
  ∃ (C : ℝ) (s N₀ : ℕ), s ≠ 0 ∧ ∀ n ≥ N₀,
    (Fintype.card E : ℝ) ^ (s * n) + 1 - C * Real.sqrt (Fintype.card E) ^ (s * n) ≤
      placeSum (Place.deg (E := E) (K := K)) (s * n)

variable {E K}

/-- **The Weil bound from the lower half of the point-count estimate.**  If every function field
over a finite field with a place of degree one satisfies `PlaceCountLowerBound`, then
`WeilBound` holds. -/
theorem weilBound_of_placeCountLowerBound
    (hlow : ∀ (E K : Type) [Field E] [Fintype E] [Field K] [Algebra E K], IsFunctionField E K →
      (∃ P : Place E K, P.deg = 1) → PlaceCountLowerBound E K) :
    WeilBound := by
  intro E K _ _ _ _ hK γ hR
  refine ⟨finite_degreeOnePlaces hK, ?_⟩
  have hq1 : 1 < Fintype.card E := Fintype.one_lt_card
  have hsq : 0 ≤ Real.sqrt (Fintype.card E) := Real.sqrt_nonneg _
  by_cases hP : ∃ P : Place E K, P.deg = 1
  swap
  · have h0 : degreeOnePlaces E K = ∅ := by
      ext P
      simp only [degreeOnePlaces, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun h => hP ⟨P, h⟩
    rw [h0, Set.ncard_empty, Nat.cast_zero]
    positivity
  obtain ⟨P₀, hP₀⟩ := hP
  have hRB : ∃ γ : ℕ, RiemannBound E K γ := ⟨γ, hR⟩
  set g := genusOf hRB with hg
  have hgγ : g ≤ γ := genusOf_le hRB hR
  -- the number of effective divisors of each large degree, and the zeta numerator
  have hD₁ : divisorDeg (Finsupp.single P₀ (1 : ℤ)) = 1 := by
    rw [divisorDeg_single, hP₀]
    norm_num
  have hc (n : ℕ) (hn : 2 * g ≤ n + 1) :
      ((Fintype.card E : ℤ) - 1) * (effCount (Place.deg (E := E) (K := K)) n : ℤ) =
        ((classesOfDeg (E := E) (K := K) 0).ncard : ℤ) *
          ((Fintype.card E : ℤ) ^ (n + 1 - g) - 1) := by
    have hf := effectiveCount_formula hK (riemannBound_genusOf hRB) hD₁ g
      (fun D hD => ell_eq_of_two_mul_genusOf_sub_one_le hK hRB hD) n hn
    rwa [Nat.card_eq_fintype_card] at hf
  obtain ⟨p, hpdeg, -, hZ⟩ := exists_zetaNumerator_of_formula
    (fun n => (effCount (Place.deg (E := E) (K := K)) n : ℤ))
    (q := (Fintype.card E : ℤ)) (by exact_mod_cast hq1.ne') _ g hc
  -- the two-sided estimate
  obtain ⟨C', s, N₀, hs, hbound⟩ := twoSided_of_lowerEstimate hK γ hR hP₀ (hlow E K hK ⟨P₀, hP₀⟩)
  have hmain := weil_of_zeta (fun P => P.deg_pos hK) (finite_places_deg_eq hK)
    (Fintype.card_pos) p hpdeg (by exact_mod_cast hZ) hs hbound
  change ((degreeOnePlaces E K).ncard : ℝ) ≤ _ at hmain
  have hgγ' : (g : ℝ) ≤ γ := by exact_mod_cast hgγ
  nlinarith

end MaximalLinearCombinations.Weil
