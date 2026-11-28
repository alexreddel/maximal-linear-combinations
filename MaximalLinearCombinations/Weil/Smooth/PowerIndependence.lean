module

public import MaximalLinearCombinations.Weil.Smooth.Place

/-!
# Bombieri's independence lemma

Let `P` be a place and `ε` a natural number.  Suppose the elements `xᵢ` have pairwise distinct
orders at `P`, and the nonzero `yᵢ` have orders at `P` in a window `[c, c + ε)` of length `ε`.
Then the orders `ε ord_P(xᵢ) + ord_P(yᵢ)` of the products `xᵢ ^ ε yᵢ` are pairwise distinct, so
the relation `∑ xᵢ ^ ε yᵢ = 0` forces every `yᵢ` to vanish.

In the Stepanov–Bombieri proof of the Weil bound this shows that the auxiliary function
`∑ xᵢ ^ ε yᵢ ^ q` is nonzero: take `xᵢ` a basis of `L(A)` with distinct orders at a place `P₀`
of degree one, and `yᵢ` in a space whose orders at `P₀` lie in a window shorter than `ε`
(Bombieri, *Counting points on curves over finite fields (d'après S. A. Stepanov)*, Séminaire
Bourbaki 1973; Stichtenoth, *Algebraic Function Fields and Codes*, Chapter 5).

The basic fact underneath is that a nonempty finite sum of nonzero elements with pairwise distinct
orders is nonzero (`Place.sum_ne_zero_of_injOn_ord`).
-/

@[expose] public section

namespace MaximalLinearCombinations.Weil

variable {E K : Type*} [Field E] [Field K] [Algebra E K]

namespace Place

variable (P : Place E K)

theorem v_lt_v_iff {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) : P.v x < P.v y ↔ P.ord y < P.ord x := by
  rw [← not_le, P.v_le_v_iff hy hx, not_le]

/-- A nonempty finite sum of nonzero elements with pairwise distinct orders at `P` is nonzero; in
fact its value is that of the term of least order. -/
theorem sum_ne_zero_of_injOn_ord {ι : Type*} {t : Finset ι} (ht : t.Nonempty) (z : ι → K)
    (hz : ∀ i ∈ t, z i ≠ 0) (hinj : Set.InjOn (fun i => P.ord (z i)) t) :
    ∑ i ∈ t, z i ≠ 0 := by
  classical
  obtain ⟨j, hjt, hj⟩ := t.exists_min_image (fun i => P.ord (z i)) ht
  have hval : P.v (∑ i ∈ t, z i) = P.v (z j) := by
    refine P.v.map_sum_eq_of_lt hjt fun i hi => ?_
    obtain ⟨hit, hij⟩ := Finset.mem_sdiff.mp hi
    have hne : i ≠ j := fun h => hij (Finset.mem_singleton.mpr h)
    rw [P.v_lt_v_iff (hz i hit) (hz j hjt)]
    exact lt_of_le_of_ne (hj i hit) fun h => hne (hinj hit hjt h.symm)
  intro h0
  rw [h0, map_zero] at hval
  exact P.v_ne_zero (hz j hjt) hval.symm

/-- If `ε a + b = ε a' + b'` with `b, b'` in a window `[c, c + ε)`, then
`a = a'`. -/
theorem eq_of_mul_add_eq_mul_add {ε : ℕ} {c a a' b b' : ℤ} (hb : c ≤ b ∧ b < c + ε)
    (hb' : c ≤ b' ∧ b' < c + ε) (h : ε * a + b = ε * a' + b') : a = a' := by
  rcases lt_trichotomy a a' with hlt | heq | hgt
  · have : (ε : ℤ) * (a + 1) ≤ ε * a' := mul_le_mul_of_nonneg_left hlt (by positivity)
    rw [mul_add, mul_one] at this
    omega
  · exact heq
  · have : (ε : ℤ) * (a' + 1) ≤ ε * a := mul_le_mul_of_nonneg_left hgt (by positivity)
    rw [mul_add, mul_one] at this
    omega

end Place

end MaximalLinearCombinations.Weil
