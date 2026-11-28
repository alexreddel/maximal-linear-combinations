module

public import MaximalLinearCombinations.Weil.Smooth.RiemannBoundFromBasis
public import MaximalLinearCombinations.Weil.Smooth.TwistedWeightUpper
public import MaximalLinearCombinations.Weil.Smooth.WeilFromLowerBound

/-!
# Lower point-count estimate from the weights of a cover

A function field with a degree-one place supplies the upper estimates for
all twists fixing a transcendental coordinate. The lower estimate for the
quotient then follows from the weighted counts for the full group and its
subgroup, allowing a fixed error in each count.
-/

public section

namespace MaximalLinearCombinations.Weil

variable {F L M : Type*} [Field F] [Fintype F] [Field L] [Algebra F L]
  [Field M] [Algebra F M]

/-- The full-group lower count and subgroup upper count imply the lower
point-count estimate on `M`, along the even exponents. -/
theorem placeCountLowerBound_of_twisted_weights (hL : IsFunctionField F L)
    {P₀ : Place F L} (hP₀ : P₀.deg = 1) {y : L} (hy : Transcendental F y)
    {G : Type*} [Group G] [Fintype G] (H : Subgroup G) [Fintype H]
    (σ : G → L ≃ₐ[F] L) (hσ : ∀ g, σ g y = y) {R X : ℕ}
    (hTotal : ∀ r > 0, Fintype.card G * (Fintype.card F ^ r - R) ≤ ∑ g, twistedWeight (σ g) r)
    (hQuot : ∀ r > 0, ∑ h : H, twistedWeight (σ h) r ≤
      Fintype.card H * placeSum (Place.deg (E := F) (K := M)) r + X) :
    PlaceCountLowerBound F M := by
  obtain ⟨γ, hR⟩ := hL.exists_riemannInequality
  obtain ⟨N₁, hUpper⟩ := eventually_twistedWeight_two_mul_le hL γ hR hP₀ hy
  let N₀ := max 1 N₁
  have hpos (n : ℕ) (hn : N₀ ≤ n) : 0 < 2 * n :=
    Nat.mul_pos (by decide) ((le_max_left 1 N₁).trans hn)
  suffices ∃ C : ℝ, ∀ n ≥ N₀,
      (Fintype.card F : ℝ) ^ (2 * n) + 1 - C * Real.sqrt (Fintype.card F) ^ (2 * n) ≤
        (placeSum (Place.deg (E := F) (K := M)) (2 * n) : ℝ) by
    obtain ⟨C, hC⟩ := this
    exact ⟨C, 2, N₀, by decide, hC⟩
  refine lower_of_twisted_weights H (q := Fintype.card F) Fintype.card_pos
    (fun g r => (twistedWeight (σ g) r : ℝ))
    (fun r => (placeSum (Place.deg (E := F) (K := M)) r : ℝ))
    (R := (R : ℝ)) (X := (X : ℝ)) (U := 2 * (γ : ℝ) + 1) 2 N₀ ?_ ?_ ?_
  · intro n hn
    have hcast : (Fintype.card F : ℝ) ^ (2 * n) ≤
        ((Fintype.card F ^ (2 * n) - R : ℕ) : ℝ) + R := by
      exact_mod_cast (show Fintype.card F ^ (2 * n) ≤ Fintype.card F ^ (2 * n) - R + R by omega)
    have hweight : (Fintype.card G : ℝ) * ((Fintype.card F ^ (2 * n) - R : ℕ) : ℝ) ≤
        ∑ g, (twistedWeight (σ g) (2 * n) : ℝ) := by
      exact_mod_cast hTotal (2 * n) (hpos n hn)
    exact (mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr hcast) (by positivity)).trans hweight
  · intro n hn
    exact_mod_cast hQuot (2 * n) (hpos n hn)
  · intro n hn g
    exact hUpper n ((le_max_right 1 N₁).trans hn) (σ g) (hσ g)

end MaximalLinearCombinations.Weil
