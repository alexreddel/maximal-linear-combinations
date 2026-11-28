module

public import MaximalLinearCombinations.Weil.Smooth.PoleDivisor
public import MaximalLinearCombinations.Weil.Smooth.TwistAverage
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Twisted places of a cover and the lower-bound combination

Let `F` be a finite field with `q` elements and `L / F` a function field.  For an
`F`-automorphism `σ` of `L` and `r ≥ 1`, the *`σ`-twisted places* are the places `Q` at which `σ`
induces the `q ^ r`-power map on the valuation ring:

  `Q.v (σ z - z ^ (q ^ r)) < 1`  for every `z` with `Q.v z ≤ 1`   (`twistedPlaces`),

and `twistedWeight σ r` is the sum of their degrees.  For `σ = 1` these are the places of
degree dividing `r`, so `twistedWeight 1 r` is the number `N_r` of points over `𝔽_{q^r}`.

* `finite_twistedPlaces`: if `σ` fixes a transcendental `y`, there are finitely many twisted
  places (each is a pole of `y` or a zero of `y ^ (q ^ r) - y`).
* `lower_of_twisted_weights`: the combination step of the lower bound.  If the twisted weights
  over a finite group `G` add up to at least `|G| (q ^ r - R)`, those over a subgroup `H` add up to
  at most `|H| N r + X`, and each is at most `q ^ r + 1 + U q ^ (r / 2)`, then
  `N r ≥ q ^ r + 1 - C q ^ (r / 2)` for a constant `C`.  This is
  `lower_bound_of_weighted_twists_with_errors` with the error terms made uniform in `r`.
-/

@[expose] public section

namespace MaximalLinearCombinations.Weil

section Twisted

variable {F L : Type*} [Field F] [Fintype F] [Field L] [Algebra F L]

/-- The places at which the automorphism `σ` induces the `#F ^ r`-power Frobenius on the
valuation ring. -/
def twistedPlaces (σ : L ≃ₐ[F] L) (r : ℕ) : Set (Place F L) :=
  {Q | ∀ z : L, Q.v z ≤ 1 → Q.v (σ z - z ^ (Fintype.card F ^ r)) < 1}

/-- The sum of the degrees of the `σ`-twisted places (zero if there are infinitely many). -/
noncomputable def twistedWeight (σ : L ≃ₐ[F] L) (r : ℕ) : ℕ :=
  ∑ᶠ Q ∈ twistedPlaces σ r, Q.deg

theorem mem_twistedPlaces {σ : L ≃ₐ[F] L} {r : ℕ} {Q : Place F L} :
    Q ∈ twistedPlaces σ r ↔
      ∀ z : L, Q.v z ≤ 1 → Q.v (σ z - z ^ (Fintype.card F ^ r)) < 1 :=
  Iff.rfl

/-- `y ^ (q ^ r) ≠ y` for a transcendental `y` and `r ≥ 1`. -/
theorem pow_card_pow_sub_ne_zero {y : L} (hy : Transcendental F y) {r : ℕ} (hr : r ≠ 0) :
    y ^ (Fintype.card F ^ r) - y ≠ 0 := by
  intro h
  apply hy
  refine ⟨Polynomial.X ^ (Fintype.card F ^ r) - Polynomial.X, ?_, ?_⟩
  · have hq : 1 < Fintype.card F ^ r :=
      Nat.one_lt_pow hr Fintype.one_lt_card
    intro h0
    have := congrArg Polynomial.natDegree h0
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by simpa using hq),
      Polynomial.natDegree_X_pow, Polynomial.natDegree_zero] at this
    omega
  · simpa using h

/-- **Finiteness of twisted places.** If `σ` fixes a transcendental element `y` and `r ≥ 1`,
every `σ`-twisted place is a pole of `y` or a zero of `y ^ (q ^ r) - y`; so there are finitely
many. -/
theorem finite_twistedPlaces (hL : IsFunctionField F L) {y : L} (hy : Transcendental F y)
    (σ : L ≃ₐ[F] L) (hσ : σ y = y) {r : ℕ} (hr : r ≠ 0) : (twistedPlaces σ r).Finite := by
  refine ((finite_zeros hL (pow_card_pow_sub_ne_zero hy hr)).union
    (finite_poles hL y)).subset fun Q hQ => ?_
  by_cases hreg : Q.v y ≤ 1
  · left
    have h := hQ y hreg
    rwa [hσ, Valuation.map_sub_swap] at h
  · exact Or.inr (lt_of_not_ge hreg)

/-- The twisted weight as a finite sum. -/
theorem twistedWeight_eq_sum {σ : L ≃ₐ[F] L} {r : ℕ} (h : (twistedPlaces σ r).Finite) :
    twistedWeight σ r = ∑ Q ∈ h.toFinset, Q.deg :=
  finsum_mem_eq_finite_toFinset_sum _ h

end Twisted

section Combine

variable {G : Type*} [Group G] [Fintype G]

/-- **The lower-bound combination**, uniform in `r`.  Let `w g r` be the twisted weights of a
finite group `G` along the exponents `r = s n`, `n ≥ N₀`.  Suppose

* (`hTotal`, from the rational subfield) `|G| (q ^ r - R) ≤ ∑_{g ∈ G} w g r`;
* (`hQuot`, from the intermediate field) `∑_{h ∈ H} w h r ≤ |H| N r + X`;
* (`hUpper`, twisted Bombieri) `w g r ≤ q ^ r + 1 + U √q ^ r` for every `g`.

Then `q ^ r + 1 - C √q ^ r ≤ N r` for all these `r`, with `C` independent of `r`. -/
theorem lower_of_twisted_weights (H : Subgroup G) [Fintype H] {q : ℕ} (hq : 1 ≤ q)
    (w : G → ℕ → ℝ) (N : ℕ → ℝ) {R X U : ℝ} (s N₀ : ℕ)
    (hTotal : ∀ n ≥ N₀, (Fintype.card G : ℝ) * ((q : ℝ) ^ (s * n) - R) ≤ ∑ g, w g (s * n))
    (hQuot : ∀ n ≥ N₀, ∑ h : H, w (h : G) (s * n) ≤ (Fintype.card H : ℝ) * N (s * n) + X)
    (hUpper : ∀ n ≥ N₀, ∀ g, w g (s * n) ≤ (q : ℝ) ^ (s * n) + 1 + U * √(q : ℝ) ^ (s * n)) :
    ∃ C : ℝ, ∀ n ≥ N₀, (q : ℝ) ^ (s * n) + 1 - C * √(q : ℝ) ^ (s * n) ≤ N (s * n) := by
  set g₀ : ℝ := (Fintype.card G : ℝ) with hg₀
  refine ⟨g₀ * |R + 1| + |X| + (g₀ - 1) * |U|, fun n hn => ?_⟩
  set Q : ℝ := (q : ℝ) ^ (s * n)
  set S : ℝ := √(q : ℝ) ^ (s * n)
  have hS1 : 1 ≤ S := one_le_pow₀ (Real.one_le_sqrt.mpr (by exact_mod_cast hq))
  have hH1 : (1 : ℝ) ≤ Fintype.card H := by exact_mod_cast Fintype.card_pos
  have hG1 : (1 : ℝ) ≤ g₀ := by
    rw [hg₀]
    exact_mod_cast Fintype.card_pos
  have key := lower_bound_of_weighted_twists_with_errors H (fun g => w g (s * n))
    (expected := Q + 1) (loss := R + 1) (error := U * S)
    (quotient := N (s * n) + X / Fintype.card H)
    (by rw [← hg₀]; convert hTotal n hn using 2; ring)
    ((hQuot n hn).trans_eq (by field_simp))
    (fun g => by have := hUpper n hn g; linarith)
  rw [← hg₀] at key
  -- bound each error term by a multiple of `S ≥ 1`
  have h1 : g₀ * (R + 1) ≤ g₀ * |R + 1| * S := by
    have : R + 1 ≤ |R + 1| * S := (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hS1)
    nlinarith
  have h2 : X / Fintype.card H ≤ |X| * S := by
    have hX : X / Fintype.card H ≤ |X| := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [le_abs_self X, abs_nonneg X]
    exact hX.trans (le_mul_of_one_le_right (abs_nonneg _) hS1)
  have h3 : (g₀ - 1) * (U * S) ≤ (g₀ - 1) * |U| * S := by
    have : U * S ≤ |U| * S := mul_le_mul_of_nonneg_right (le_abs_self U) (by linarith)
    nlinarith
  nlinarith

end Combine

end MaximalLinearCombinations.Weil
