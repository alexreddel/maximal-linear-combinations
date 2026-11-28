module

public import MaximalLinearCombinations.Weil.Smooth.WeilBound

/-!
# Counting points with the Weil bound

Let `K/E` be a function field over a field with `Q` elements, satisfying Riemann's inequality
`ℓ(D) ≥ deg D + 1 - γ`. By the Weil bound it has at most `Q + 1 + 2 γ √Q` places of degree one.
If all but `S` points of a set inject into these places and `2 γ + S ≤ c`, the set has at most
`Q + 1 + c s` elements for every `s` with `Q ≤ s²`.
-/

@[expose] public section

namespace MaximalLinearCombinations.Weil.Singular

/-- The Weil estimate `n ≤ Q + 1 + 2 γ √Q` with `S` extra points and `2 γ + S ≤ c` gives
`n + S ≤ Q + 1 + c s` whenever `Q ≤ s²`. -/
private theorem add_le_of_weilEstimate {q s γ n S c : ℕ} (hq : 0 < q) (hs : q ≤ s ^ 2)
    (hcount : (n : ℝ) ≤ q + 1 + 2 * γ * Real.sqrt q) (hc : 2 * γ + S ≤ c) :
    n + S ≤ q + 1 + c * s := by
  have hs₁ : 1 ≤ s := Nat.one_le_iff_ne_zero.mpr fun h => by simp [h] at hs; omega
  have hsqrt : Real.sqrt q ≤ s := Real.sqrt_le_left (by positivity) |>.mpr (by exact_mod_cast hs)
  have hn : n ≤ q + 1 + 2 * γ * s := by
    have : (n : ℝ) ≤ q + 1 + 2 * γ * s := hcount.trans (by gcongr)
    exact_mod_cast this
  calc
    n + S ≤ q + 1 + 2 * γ * s + S * s := by gcongr; exact Nat.le_mul_of_pos_right S hs₁
    _ = q + 1 + (2 * γ + S) * s := by ring
    _ ≤ q + 1 + c * s := by gcongr

variable {α E K : Type} [Finite α] [Field E] [Fintype E] [Field K] [Algebra E K]

/-- If the elements of `α` outside `bad` inject into the degree-one places of a function field
satisfying Riemann's inequality with parameter `γ`, and `2 γ + #bad ≤ c`, then
`#α ≤ Q + 1 + c s` for every `s` with `Q ≤ s²`, where `Q = #E`. -/
theorem card_le_of_embedding_degreeOnePlaces (hK : IsFunctionField E K) {γ c s : ℕ}
    (hRR : ∀ D : Divisor E K, divisorDeg D + 1 - (γ : ℤ) ≤ (ell D : ℤ))
    (bad : Set α) (toPlaces : (badᶜ : Set α) ↪ degreeOnePlaces E K)
    (hc : 2 * γ + bad.ncard ≤ c) (hs : Fintype.card E ≤ s ^ 2) :
    Nat.card α ≤ Fintype.card E + 1 + c * s := by
  obtain ⟨hfinite, hcount⟩ := weilBound E K hK γ hRR
  have : Finite (degreeOnePlaces E K) := hfinite.to_subtype
  have hgood : Nat.card (badᶜ : Set α) ≤ (degreeOnePlaces E K).ncard :=
    Nat.card_le_card_of_injective toPlaces toPlaces.injective
  rw [← Set.ncard_compl_add_ncard bad, ← Nat.card_coe_set_eq]
  exact (Nat.add_le_add_right hgood _).trans
    (add_le_of_weilEstimate Fintype.card_pos hs hcount hc)

end MaximalLinearCombinations.Weil.Singular
