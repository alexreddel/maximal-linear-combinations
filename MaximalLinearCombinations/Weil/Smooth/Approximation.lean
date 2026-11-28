module

public import MaximalLinearCombinations.Weil.Smooth.Place

/-!
# The weak approximation theorem

Let `s` be a finite set of places of `K/E`.  Given elements `y P ∈ K` for `P ∈ s` and an integer
`r`, there is `z ∈ K` with `ord_P (z - y P) > r` for every `P ∈ s`, that is,
`P.v (z - y P) < exp (-r)` (Stichtenoth, Theorem 1.3.1).

The proof follows Stichtenoth: first an element with a zero at one place and poles at the
others, then an element close to `1` at one place and close to `0` at the others, and finally a
linear combination of these.
-/

@[expose] public section

namespace MaximalLinearCombinations.Weil

variable {E K : Type*} [Field E] [Field K] [Algebra E K]

/-- Values below one are at most `exp (-1)`. -/
theorem WithZero.le_exp_neg_one_of_lt_one {γ : WithZero (Multiplicative ℤ)} (h : γ < 1) :
    γ ≤ WithZero.exp (-1) := by
  induction γ using WithZero.expRecOn with
  | zero => exact zero_le
  | exp k =>
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at h
    rw [WithZero.exp_le_exp]
    omega

/-- Values above one are at least `exp 1`. -/
theorem WithZero.exp_one_le_of_one_lt {γ : WithZero (Multiplicative ℤ)} (h : 1 < γ) :
    WithZero.exp 1 ≤ γ := by
  induction γ using WithZero.expRecOn with
  | zero => exact absurd h (not_lt.mpr zero_le)
  | exp k =>
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at h
    rw [WithZero.exp_le_exp]
    omega

/-- In `ℤᵐ⁰`, the equation `γ ^ r = δ` with `γ ≠ 0` and `δ ≠ 1` has finitely many solutions. -/
private theorem finite_setOf_pow_eq {γ δ : WithZero (Multiplicative ℤ)} (hγ : γ ≠ 0)
    (hδ : δ ≠ 1) : {r : ℕ | γ ^ r = δ}.Finite := by
  by_cases h1 : γ = 1
  · simp [h1, Ne.symm hδ]
  · exact Set.Subsingleton.finite fun a ha b hb =>
      pow_right_injective₀ (zero_lt_iff.mpr hγ) h1 (ha.trans hb.symm)

namespace Place

/-- **Step 1.** For a place `P` outside a finite set `T` there is an element with a zero at `P`
and a pole at every place of `T`. -/
theorem exists_zero_and_poles (P : Place E K) (T : Finset (Place E K)) (hPT : P ∉ T) :
    ∃ u : K, P.v u < 1 ∧ ∀ Q ∈ T, 1 < Q.v u := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    obtain ⟨t, ht⟩ := P.exists_uniformizer
    refine ⟨t, ?_, by simp⟩
    rw [ht, ← WithZero.exp_zero, WithZero.exp_lt_exp]
    norm_num
  | insert Q T hQT ih =>
    have hPQ : P ≠ Q := fun h => hPT (h ▸ Finset.mem_insert_self _ _)
    obtain ⟨y, hPy, hTy⟩ := ih (fun h => hPT (Finset.mem_insert_of_mem h))
    by_cases hQy : 1 < Q.v y
    · exact ⟨y, hPy, fun Q' hQ' => by
        rcases Finset.mem_insert.mp hQ' with rfl | h
        · exact hQy
        · exact hTy Q' h⟩
    push Not at hQy
    obtain ⟨z, hPz, hQz⟩ := exists_v_lt_one_one_lt_v hPQ
    -- choose `r ≥ 1` with `Q'.v (z ^ r) ≠ Q'.v y` for every `Q' ∈ T`
    have hz : z ≠ 0 := by
      rintro rfl
      simp at hQz
    have hB : {r : ℕ | ∃ Q' ∈ T, Q'.v z ^ r = Q'.v y}.Finite :=
      (T.finite_toSet.biUnion fun Q' hQ' =>
        finite_setOf_pow_eq ((Q'.v.ne_zero_iff).mpr hz) (hTy Q' hQ').ne').subset
        fun r ⟨Q', hQ', h⟩ => Set.mem_biUnion hQ' h
    obtain ⟨r, hr⟩ := (hB.union (Set.finite_singleton 0)).infinite_compl.nonempty
    simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_singleton_iff, not_or] at hr
    obtain ⟨hrB, hr0⟩ := hr
    refine ⟨y + z ^ r, ?_, ?_⟩
    · refine lt_of_le_of_lt (P.v.map_add _ _) (max_lt hPy ?_)
      rw [map_pow]
      exact pow_lt_one₀ zero_le hPz hr0
    · intro Q' hQ'
      rcases Finset.mem_insert.mp hQ' with rfl | hQ'T
      · have : Q'.v y < Q'.v (z ^ r) := by
          rw [map_pow]
          exact hQy.trans_lt (one_lt_pow₀ hQz hr0)
        rw [Valuation.map_add_eq_of_lt_right _ this, map_pow]
        exact one_lt_pow₀ hQz hr0
      · have hne : Q'.v (z ^ r) ≠ Q'.v y := by
          rw [map_pow]
          exact fun h => hrB ⟨Q', hQ'T, h⟩
        rcases lt_or_gt_of_ne hne with h | h
        · rw [Valuation.map_add_eq_of_lt_left _ h]
          exact hTy Q' hQ'T
        · rw [Valuation.map_add_eq_of_lt_right _ h]
          exact (hTy Q' hQ'T).trans h

/-- **Step 2.** For a place `P` of a finite set `s` and an integer `r` there is an element `w` with
`ord_P (w - 1) > r` and `ord_Q w > r` for the other places `Q ∈ s`. -/
theorem exists_near_one_near_zero (P : Place E K) (s : Finset (Place E K)) (r : ℤ) :
    ∃ w : K, P.v (w - 1) < WithZero.exp (-r) ∧
      ∀ Q ∈ s, Q ≠ P → Q.v w < WithZero.exp (-r) := by
  classical
  obtain ⟨u, hPu, hQu⟩ := P.exists_zero_and_poles (s.erase P) (Finset.notMem_erase P s)
  set m : ℕ := r.toNat + 1 with hm
  have hm0 : m ≠ 0 := by omega
  have hmr : -(m : ℤ) < -r := by omega
  have hPum : P.v (u ^ m) < 1 := by
    rw [map_pow]
    exact pow_lt_one₀ zero_le hPu hm0
  have hP1 : P.v (1 + u ^ m) = 1 := by
    rw [Valuation.map_add_eq_of_lt_left _ (by rw [map_one]; exact hPum), map_one]
  have hden : (1 : K) + u ^ m ≠ 0 := by
    intro h
    rw [h, map_zero] at hP1
    exact zero_ne_one hP1
  refine ⟨(1 + u ^ m)⁻¹, ?_, fun Q hQ hQP => ?_⟩
  · have : (1 + u ^ m)⁻¹ - 1 = -(u ^ m) * (1 + u ^ m)⁻¹ := by
      field_simp
      ring
    rw [this, map_mul, Valuation.map_neg, map_inv₀, hP1, inv_one, mul_one, map_pow]
    calc P.v u ^ m ≤ WithZero.exp (-1) ^ m :=
          pow_le_pow_left₀ zero_le (WithZero.le_exp_neg_one_of_lt_one hPu) m
      _ = WithZero.exp (-(m : ℤ)) := by
          rw [← WithZero.exp_nsmul, nsmul_eq_mul, mul_neg_one]
      _ < WithZero.exp (-r) := WithZero.exp_lt_exp.mpr hmr
  · have hQu' := hQu Q (Finset.mem_erase.mpr ⟨hQP, hQ⟩)
    have hQum : 1 < Q.v (u ^ m) := by
      rw [map_pow]
      exact one_lt_pow₀ hQu' hm0
    have hQ1 : Q.v (1 + u ^ m) = Q.v (u ^ m) := by
      rw [Valuation.map_add_eq_of_lt_right _ (by rw [map_one]; exact hQum)]
    rw [map_inv₀, hQ1, map_pow]
    have hle : WithZero.exp (m : ℤ) ≤ Q.v u ^ m := by
      calc WithZero.exp (m : ℤ) = WithZero.exp 1 ^ m := by
            rw [← WithZero.exp_nsmul, nsmul_eq_mul, mul_one]
        _ ≤ Q.v u ^ m := pow_le_pow_left₀ zero_le (WithZero.exp_one_le_of_one_lt hQu') m
    calc (Q.v u ^ m)⁻¹ ≤ (WithZero.exp (m : ℤ))⁻¹ :=
          inv_anti₀ (zero_lt_iff.mpr WithZero.exp_ne_zero) hle
      _ = WithZero.exp (-(m : ℤ)) := (WithZero.exp_neg _).symm
      _ < WithZero.exp (-r) := WithZero.exp_lt_exp.mpr hmr

/-- **The weak approximation theorem** (Stichtenoth, Theorem 1.3.1, in the form
`ord_P (z - y P) > r`). -/
theorem exists_approximation (s : Finset (Place E K)) (y : Place E K → K) (r : ℤ) :
    ∃ z : K, ∀ P ∈ s, P.v (z - y P) < WithZero.exp (-r) := by
  classical
  -- a common bound `Q.v (y P) ≤ exp c`
  obtain ⟨c, hc⟩ : ∃ c : ℤ, ∀ P ∈ s, ∀ Q ∈ s, Q.v (y P) ≤ WithZero.exp c := by
    obtain ⟨c, hc⟩ := Finset.bddAbove ((s ×ˢ s).image fun pq : Place E K × Place E K =>
      WithZero.log (pq.2.v (y pq.1)))
    refine ⟨c, fun P hP Q hQ => ?_⟩
    by_cases h0 : Q.v (y P) = 0
    · rw [h0]
      exact zero_le
    · rw [← WithZero.log_le_iff_le_exp h0]
      exact hc (Finset.mem_image.mpr ⟨(P, Q), Finset.mem_product.mpr ⟨hP, hQ⟩, rfl⟩)
  choose w hw1 hw0 using fun P : Place E K => P.exists_near_one_near_zero s (r + c)
  refine ⟨∑ Q ∈ s, y Q * w Q, fun P hP => ?_⟩
  have hsplit : ∑ Q ∈ s, y Q * w Q - y P =
      ∑ Q ∈ s, (y Q * w Q - if Q = P then y P else 0) := by
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' s P]
    simp only [hP, ↓reduceIte]
  rw [hsplit]
  refine P.v.map_sum_lt WithZero.exp_ne_zero fun Q hQ => ?_
  have hexp : WithZero.exp c * WithZero.exp (-(r + c)) = WithZero.exp (-r) := by
    rw [← WithZero.exp_add]
    congr 1
    ring
  by_cases hQP : Q = P
  · subst hQP
    simp only [↓reduceIte]
    rw [← mul_sub_one, map_mul, ← hexp]
    exact (mul_le_mul_left (hc Q hP Q hP) _).trans_lt
      (mul_lt_mul_of_pos_left (hw1 Q) (zero_lt_iff.mpr WithZero.exp_ne_zero))
  · simp only [hQP, ↓reduceIte]
    rw [sub_zero, map_mul, ← hexp]
    exact (mul_le_mul_left (hc Q hQ P hP) _).trans_lt
      (mul_lt_mul_of_pos_left (hw0 Q P hP (Ne.symm hQP)) (zero_lt_iff.mpr WithZero.exp_ne_zero))

end Place

end MaximalLinearCombinations.Weil
