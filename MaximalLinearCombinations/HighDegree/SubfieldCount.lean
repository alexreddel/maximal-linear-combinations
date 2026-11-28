module

public import MaximalLinearCombinations.HighDegree.FormCount
public import MaximalLinearCombinations.HighDegree.Reduction
public import MaximalLinearCombinations.HighDegree.Zeros
public import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Counting the points on forms over a subfield

Let `E` be a finite extension of the finite field `k` with `q` elements, with `Q` elements.  For
`g ≥ 1` and `e ≥ 1`, the points `(a, b, 1)` of `E` lying on some nonzero form of degree `e` whose
coefficients are fixed by the `g`-th power of Frobenius number at most

`(1 + q ^ g + ⋯ + (q ^ g) ^ ((e + 2).choose 2 - 1)) · e Q² / (Q - 1)`.

Indeed such forms have coefficients in a set of at most `q ^ g` elements, each has at most
`e Q² / (Q - 1)` zeros, and each point lies on all the nonzero multiples of a form by fixed
scalars.  These are the forbidden curves defined over proper subfields; only the elementary zero
count is needed for them.
-/

@[expose] public section

open MvPolynomial Finset

namespace MaximalLinearCombinations

variable (k : Type*) [Field k] {E : Type*} [Field E] [Fintype E]

open Classical in
/-- The elements of `E` fixed by the `g`-th power of the Frobenius of `k`. -/
noncomputable def fixFinset (g : ℕ) : Finset E :=
  Finset.univ.filter fun c => c ^ Nat.card k ^ g = c

open Classical in
/-- The points `(a, b, 1)` lying on a nonzero form of degree `e` whose coefficients are fixed by
the `g`-th power of Frobenius. -/
noncomputable def badSub (g e : ℕ) : Finset (E × E) :=
  Finset.univ.filter fun p => ∃ H : MvPolynomial (Fin 3) E,
    H ≠ 0 ∧ H.IsHomogeneous e ∧ IsFrobFixed k g H ∧ eval ![p.1, p.2, 1] H = 0

variable {k}

omit [Field k] in
theorem mem_fixFinset {g : ℕ} {c : E} : c ∈ fixFinset k g ↔ c ^ Nat.card k ^ g = c := by
  simp [fixFinset]

variable [Finite k]

theorem card_fixFinset_le {g : ℕ} (hg : 0 < g) :
    (fixFinset k g : Finset E).card ≤ Nat.card k ^ g := by
  classical
  have hq : 1 < Nat.card k ^ g := Nat.one_lt_pow hg.ne' Finite.one_lt_card
  have h0 : (Polynomial.X ^ Nat.card k ^ g - Polynomial.X : Polynomial E) ≠ 0 :=
    Polynomial.X_pow_sub_X_ne_zero hq
  have hsub : (fixFinset k g : Finset E).val ⊆
      (Polynomial.X ^ Nat.card k ^ g - Polynomial.X : Polynomial E).roots := by
    intro c hc
    rw [Polynomial.mem_roots h0, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, mem_fixFinset.mp (Finset.mem_val.mp hc), sub_self]
  exact (Polynomial.card_le_degree_of_subset_roots hsub).trans
    (Polynomial.natDegree_X_pow_sub_X hq).le

theorem zero_mem_fixFinset {g : ℕ} : (0 : E) ∈ fixFinset k g :=
  mem_fixFinset.mpr (zero_pow (pow_pos Finite.card_pos g).ne')

omit [Field k] [Finite k] in
theorem one_mem_fixFinset {g : ℕ} : (1 : E) ∈ fixFinset k g := mem_fixFinset.mpr (one_pow _)

theorem two_le_card_fixFinset {g : ℕ} : 2 ≤ (fixFinset k g : Finset E).card := by
  classical
  have h : ({0, 1} : Finset E) ⊆ fixFinset k g := by
    intro c hc
    rcases Finset.mem_insert.mp hc with rfl | hc
    · exact zero_mem_fixFinset
    · rw [Finset.mem_singleton.mp hc]
      exact one_mem_fixFinset
  exact (Finset.card_pair (zero_ne_one (α := E))).symm.le.trans (Finset.card_le_card h)

/-- **The count for forms over a subfield.** -/
theorem card_badSub_mul_le {g e : ℕ} (hg : 0 < g) :
    (badSub k g e : Finset (E × E)).card * (Fintype.card E - 1) ≤
      (∑ i ∈ Finset.range ((e + 2).choose 2), (Nat.card k ^ g) ^ i) * (e * Fintype.card E ^ 2) := by
  classical
  set S : Finset E := fixFinset k g
  set Q := Fintype.card E
  have hQ2 : 2 ≤ Q := Fintype.one_lt_card
  -- the nonzero forms with fixed coefficients
  let t : Finset (MvPolynomial (Fin 3) E) := (formsOver e S).filter fun H =>
    H ≠ 0 ∧ H.IsHomogeneous e ∧ IsFrobFixed k g H
  have hmem : ∀ H : MvPolynomial (Fin 3) E, H ≠ 0 → H.IsHomogeneous e → IsFrobFixed k g H →
      H ∈ t := fun H h0 hh hf =>
    Finset.mem_filter.mpr ⟨mem_formsOver hh fun m => mem_fixFinset.mpr (hf m), h0, hh, hf⟩
  have htcard : t.card + 1 ≤ S.card ^ (e + 2).choose 2 := by
    have h0 : (0 : MvPolynomial (Fin 3) E) ∈ formsOver e S :=
      mem_formsOver (isHomogeneous_zero _ _ _) fun _ => by simpa using zero_mem_fixFinset
    have hsub : t ⊆ (formsOver e S).erase 0 := fun H hH =>
      Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hH).2.1, (Finset.mem_filter.mp hH).1⟩
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem h0] at h1
    have h2 := card_formsOver_le e S
    have h3 : 0 < (formsOver e S).card := Finset.card_pos.mpr ⟨0, h0⟩
    omega
  -- double counting
  have hdc : (badSub k g e : Finset (E × E)).card * (S.card - 1) ≤
      t.card * (e * Q ^ 2 / (Q - 1)) := by
    refine Finset.card_mul_le_card_mul (fun (p : E × E) (H : MvPolynomial (Fin 3) E) =>
      eval ![p.1, p.2, 1] H = 0) (fun p hp => ?_) (fun H hH => ?_)
    · obtain ⟨H₀, hH₀0, hH₀h, hH₀f, hH₀p⟩ := (Finset.mem_filter.mp hp).2
      rw [← Finset.card_erase_of_mem (zero_mem_fixFinset (k := k) (E := E) (g := g))]
      refine Finset.card_le_card_of_injOn (fun c : E => C c * H₀) (fun c hc => ?_)
        (fun c _ c' _ h => ?_)
      · obtain ⟨hc0, hcS⟩ := Finset.mem_erase.mp hc
        have hcfix := mem_fixFinset.mp hcS
        refine Finset.mem_filter.mpr ⟨hmem _ (mul_ne_zero (C_ne_zero.mpr hc0) hH₀0)
          (hH₀h.C_mul c) (fun m => ?_), ?_⟩
        · rw [coeff_C_mul, mul_pow, hcfix, hH₀f m]
        · change eval ![p.1, p.2, 1] (C c * H₀) = 0
          rw [map_mul, hH₀p, mul_zero]
      · exact C_injective _ _ (mul_right_cancel₀ hH₀0 h)
    · obtain ⟨-, hH0, hHh, -⟩ := Finset.mem_filter.mp hH
      have hsub : (badSub k g e : Finset (E × E)).bipartiteBelow
          (fun (p : E × E) (H : MvPolynomial (Fin 3) E) => eval ![p.1, p.2, 1] H = 0) H ⊆
          affineZeros H := fun p hp => mem_affineZeros.mpr (Finset.mem_filter.mp hp).2
      refine (Finset.card_le_card hsub).trans ?_
      rw [Nat.le_div_iff_mul_le (by omega)]
      exact card_affineZeros_mul_le hHh hH0
  -- clear the denominators
  have hS2 : 2 ≤ S.card := two_le_card_fixFinset
  have hSq : S.card ≤ Nat.card k ^ g := card_fixFinset_le hg
  have hgeom := pred_mul_geomSum_add_one (x := S.card) (by omega) ((e + 2).choose 2)
  have hdiv : e * Q ^ 2 / (Q - 1) * (Q - 1) ≤ e * Q ^ 2 := Nat.div_mul_le_self _ _
  have hmono : ∑ i ∈ Finset.range ((e + 2).choose 2), S.card ^ i ≤
      ∑ i ∈ Finset.range ((e + 2).choose 2), (Nat.card k ^ g) ^ i :=
    Finset.sum_le_sum fun i _ => Nat.pow_le_pow_left hSq i
  have key : (badSub k g e : Finset (E × E)).card * (Q - 1) * (S.card - 1) ≤
      (∑ i ∈ Finset.range ((e + 2).choose 2), S.card ^ i) * (e * Q ^ 2) * (S.card - 1) := by
    calc (badSub k g e : Finset (E × E)).card * (Q - 1) * (S.card - 1)
        = (badSub k g e : Finset (E × E)).card * (S.card - 1) * (Q - 1) := by ring
      _ ≤ t.card * (e * Q ^ 2 / (Q - 1)) * (Q - 1) := Nat.mul_le_mul_right _ hdc
      _ = t.card * (e * Q ^ 2 / (Q - 1) * (Q - 1)) := by ring
      _ ≤ t.card * (e * Q ^ 2) := Nat.mul_le_mul_left _ hdiv
      _ ≤ ((S.card - 1) * ∑ i ∈ Finset.range ((e + 2).choose 2), S.card ^ i) * (e * Q ^ 2) := by
        refine Nat.mul_le_mul_right _ ?_
        omega
      _ = (∑ i ∈ Finset.range ((e + 2).choose 2), S.card ^ i) * (e * Q ^ 2) * (S.card - 1) := by
        ring
  exact (Nat.le_of_mul_le_mul_right key (by omega)).trans (Nat.mul_le_mul_right _ hmono)

end MaximalLinearCombinations
