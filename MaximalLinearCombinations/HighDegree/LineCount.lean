module

public import MaximalLinearCombinations.Factor
public import MaximalLinearCombinations.HighDegree.InequalityTwo
public import MaximalLinearCombinations.HighDegree.RationalCount
public import MaximalLinearCombinations.HomogeneousFactor

/-!
# Counting irreducible forms over the field with two elements

Over the field with two elements there are seven lines.  A form of degree `m ≥ 2` divisible by a
line is reducible, so it is not geometrically irreducible.  The multiples of one line number
`2 ^ dim(m - 1) - 1`, and the common multiples of two lines at most `2 ^ dim(m - 2) - 1`, so by
the first two terms of inclusion–exclusion at least

`7 (2 ^ dim(m - 1) - 1) - 21 (2 ^ dim(m - 2) - 1)`

nonzero forms of degree `m` are divisible by a line.  This gives the bound `irrBoundTwo` for
the number of geometrically irreducible forms.
-/

@[expose] public section

open MvPolynomial Finset

namespace MaximalLinearCombinations

/-- The first two terms of inclusion–exclusion: if each of the sets `A i` has at least `a`
elements and any two of them share at most `b`, their union has at least
`n a - b (0 + 1 + ⋯ + (n - 1))` elements, where `n` is the number of sets. -/
private theorem card_mul_le_card_biUnion_add {ι α : Type*} [DecidableEq α] (s : Finset ι)
    (A : ι → Finset α) (a b : ℕ) (ha : ∀ i ∈ s, a ≤ (A i).card)
    (hb : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (A i ∩ A j).card ≤ b) :
    s.card * a ≤ (s.biUnion A).card + b * ∑ i ∈ Finset.range s.card, i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    have ih' := ih (fun i hi => ha i (Finset.mem_insert_of_mem hi)) fun i hi j hj hij =>
      hb i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
    rw [Finset.card_insert_of_notMem hx, Finset.biUnion_insert, Finset.sum_range_succ]
    have hunion := Finset.card_union_add_card_inter (A x) (s.biUnion A)
    have hinter : (A x ∩ s.biUnion A).card ≤ s.card * b := by
      rw [Finset.inter_biUnion]
      refine Finset.card_biUnion_le.trans ?_
      calc ∑ j ∈ s, (A x ∩ A j).card ≤ ∑ _j ∈ s, b :=
            Finset.sum_le_sum fun j hj => hb x (Finset.mem_insert_self _ _) j
              (Finset.mem_insert_of_mem hj) (by rintro rfl; exact hx hj)
        _ = s.card * b := by simp
    have hax := ha x (Finset.mem_insert_self x s)
    nlinarith [ih', hunion, hinter, hax]

variable {k : Type*} [Field k] [Fintype k]

/-- Over the field with two elements, the geometrically irreducible forms of degree `m ≥ 2` are
at most `2 ^ dim(m) - 1 - 7 (2 ^ dim(m - 1) - 1) + 21 (2 ^ dim(m - 2) - 1)` in number. -/
private theorem card_irrForms_add_le_of_card_two (hq : Fintype.card k = 2) {m : ℕ} (hm : 2 ≤ m) :
    (irrForms k m).card + 7 * (2 ^ (m + 1).choose 2 - 1) ≤
      2 ^ (m + 2).choose 2 - 1 + 21 * (2 ^ m.choose 2 - 1) := by
  classical
  -- the nonzero forms of degree `j`
  set nz : ℕ → Finset (MvPolynomial (Fin 3) k) := fun j =>
    (formsOver j (Finset.univ : Finset k)).erase 0 with hnz
  have hmem : ∀ j (F : MvPolynomial (Fin 3) k), F ∈ nz j ↔ F.IsHomogeneous j ∧ F ≠ 0 :=
    fun j F => by
      rw [hnz, Finset.mem_erase]
      exact ⟨fun h => ⟨isHomogeneous_of_mem_formsOver h.2, h.1⟩,
        fun h => ⟨h.2, mem_formsOver h.1 fun _ => Finset.mem_univ _⟩⟩
  have hcard : ∀ j, (nz j).card = 2 ^ (j + 2).choose 2 - 1 := fun j => by
    rw [hnz, Finset.card_erase_of_mem (mem_formsOver (isHomogeneous_zero _ _ _)
      fun _ => Finset.mem_univ _), card_formsOver_univ, hq]
  have h01 : ∀ a : k, a = 0 ∨ a = 1 := fun a => by
    have h := FiniteField.pow_card a
    rw [hq] at h
    have h' : a * (a - 1) = 0 := by linear_combination h
    exact (mul_eq_zero.mp h').imp_right sub_eq_zero.mp
  -- the multiples of a line
  set A : MvPolynomial (Fin 3) k → Finset (MvPolynomial (Fin 3) k) := fun L =>
    (nz (m - 1)).image fun G => L * G with hA
  have hAcard : ∀ L ∈ nz 1, 2 ^ (m + 1).choose 2 - 1 ≤ (A L).card := fun L hL => by
    have hL0 := ((hmem 1 L).mp hL).2
    rw [hA, Finset.card_image_of_injective _ (mul_right_injective₀ hL0), hcard,
      show m - 1 + 2 = m + 1 by omega]
  have hAinter : ∀ L ∈ nz 1, ∀ L' ∈ nz 1, L ≠ L' →
      (A L ∩ A L').card ≤ 2 ^ m.choose 2 - 1 := by
    intro L hL L' hL' hne
    obtain ⟨hLh, hL0⟩ := (hmem 1 L).mp hL
    obtain ⟨hL'h, hL'0⟩ := (hmem 1 L').mp hL'
    have hsub : A L ∩ A L' ⊆ (nz (m - 2)).image fun G => L * L' * G := by
      intro F hF
      obtain ⟨hFL, hFL'⟩ := Finset.mem_inter.mp hF
      obtain ⟨G, hG, rfl⟩ := Finset.mem_image.mp hFL
      obtain ⟨G', hG', hGG'⟩ := Finset.mem_image.mp hFL'
      obtain ⟨hG'h, hG'0⟩ := (hmem (m - 1) G').mp hG'
      have hLprime : Prime L := irreducible_iff_prime.mp (irreducible_of_isHomogeneous_one hLh hL0)
      have hdvd : L ∣ L' * G' := ⟨G, hGG'⟩
      rcases hLprime.dvd_or_dvd hdvd with h1 | h1
      · -- `L` divides `L'`: then they are equal
        exfalso
        obtain ⟨c, hc⟩ := h1
        obtain ⟨-, hch, hdeg⟩ := isHomogeneous_of_mul (hc ▸ hL'h) (hc ▸ hL'0)
        rw [hLh.totalDegree hL0] at hdeg
        have hc0 : c.totalDegree = 0 := by omega
        rw [totalDegree_eq_zero_iff_eq_C.mp hc0] at hc
        rcases h01 (c.coeff 0) with h0 | h1'
        · rw [h0, C_0, mul_zero] at hc
          exact hL'0 hc
        · rw [h1', C_1, mul_one] at hc
          exact hne hc.symm
      · obtain ⟨G'', rfl⟩ := h1
        have hG''0 : G'' ≠ 0 := right_ne_zero_of_mul hG'0
        obtain ⟨-, hG''h, hdeg⟩ := isHomogeneous_of_mul hG'h hG'0
        rw [hLh.totalDegree hL0] at hdeg
        have hG''deg : G''.totalDegree = m - 2 := by omega
        refine Finset.mem_image.mpr ⟨G'', (hmem (m - 2) G'').mpr ⟨hG''deg ▸ hG''h, hG''0⟩, ?_⟩
        rw [← hGG']
        ring
    refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
    rw [hcard, show m - 2 + 2 = m by omega]
  -- the lines
  have hlines : (nz 1).card = 7 := by rw [hcard]; rfl
  have hbonf := card_mul_le_card_biUnion_add (nz 1) A _ _ hAcard hAinter
  rw [hlines, show ∑ i ∈ Finset.range 7, i = 21 from rfl] at hbonf
  -- irreducible forms are not multiples of a line
  have hUsub : (nz 1).biUnion A ⊆ nz m := by
    intro F hF
    obtain ⟨L, hL, hFA⟩ := Finset.mem_biUnion.mp hF
    obtain ⟨G, hG, rfl⟩ := Finset.mem_image.mp hFA
    obtain ⟨hLh, hL0⟩ := (hmem 1 L).mp hL
    obtain ⟨hGh, hG0⟩ := (hmem (m - 1) G).mp hG
    refine (hmem m _).mpr ⟨?_, mul_ne_zero hL0 hG0⟩
    have h := hLh.mul hGh
    rwa [show 1 + (m - 1) = m by omega] at h
  have hIsub : irrForms k m ⊆ nz m := fun F hF =>
    (hmem m F).mpr ⟨(mem_irrForms.mp hF).1, (mem_irrForms.mp hF).2.ne_zero⟩
  have hdisj : Disjoint (irrForms k m) ((nz 1).biUnion A) := by
    rw [Finset.disjoint_left]
    intro F hFirr hF
    obtain ⟨L, hL, hFA⟩ := Finset.mem_biUnion.mp hF
    obtain ⟨G, hG, rfl⟩ := Finset.mem_image.mp hFA
    obtain ⟨hLh, hL0⟩ := (hmem 1 L).mp hL
    obtain ⟨hGh, hG0⟩ := (hmem (m - 1) G).mp hG
    have hirr := (mem_irrForms.mp hFirr).2.irreducible
    rcases hirr.isUnit_or_isUnit rfl with hu | hu
    · have := (isUnit_iff_totalDegree_of_isReduced.mp hu).2
      rw [hLh.totalDegree hL0] at this
      omega
    · have := (isUnit_iff_totalDegree_of_isReduced.mp hu).2
      rw [hGh.totalDegree hG0] at this
      omega
  have hunion := Finset.card_le_card (Finset.union_subset hIsub hUsub)
  rw [Finset.card_union_of_disjoint hdisj, hcard] at hunion
  omega

/-- Over the field with two elements, `irrBoundTwo d` bounds the number of geometrically
irreducible forms of each degree, for `d ≥ 3`. -/
theorem card_irrForms_le_irrBoundTwo (hq : Fintype.card k = 2) {d : ℕ} (hd : 3 ≤ d) (m : ℕ) :
    (irrForms k m).card ≤ irrBoundTwo d m := by
  rw [irrBoundTwo]
  split_ifs with hmd
  · obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
    obtain rfl : m = n := by omega
    have h := card_irrForms_add_le_of_card_two hq (m := m) (by omega)
    have h1 : 1 ≤ 2 ^ (m + 1).choose 2 := Nat.one_le_pow _ _ (by norm_num)
    have h2 : 1 ≤ 2 ^ m.choose 2 := Nat.one_le_pow _ _ (by norm_num)
    have h3 : 1 ≤ 2 ^ (m + 2).choose 2 := Nat.one_le_pow _ _ (by norm_num)
    rw [show m + 1 + 1 = m + 2 from rfl, show m + 1 - 1 = m from rfl]
    omega
  · have h := card_irrForms_add_one_le (k := k) m
    rw [hq] at h
    omega

end MaximalLinearCombinations
