module

public import MaximalLinearCombinations.Weil.Smooth.Approximation
public import MaximalLinearCombinations.Weil.Smooth.Degree

/-!
# The zeros of an element: the bound `∑ ord_P(x) deg P ≤ [K : E(x)]`

Let `x ≠ 0` and let `s` be a finite set of zeros of `x`.  Then
`∑_{P ∈ s} ord_P(x) deg P ≤ [K : E(x)]` (the first half of Stichtenoth, Theorem 1.4.11).

For each `P ∈ s` we choose, by weak approximation, an element `z_P` of order one at `P` and
integral at the other places of `s`, and representatives `y_{P,j} ∈ O_P` of a basis of the residue
field of `P` that have large order at the other places of `s`.  The `∑_P ord_P(x) deg P` elements
`z_P ^ a y_{P,j}` (`0 ≤ a < ord_P x`) are linearly independent over `E(x)`: in a relation with a
coefficient of nonzero constant term, choose such a coefficient at a place `P` with the smallest
possible exponent `a`; at `P` the terms with this exponent dominate all the others.
-/

@[expose] public section

open Polynomial IntermediateField
open scoped algebraAdjoinAdjoin

namespace MaximalLinearCombinations.Weil

variable {E K : Type*} [Field E] [Field K] [Algebra E K]

private theorem exp_neg_le_one {n : ℤ} (hn : 0 ≤ n) : WithZero.exp (-n) ≤ 1 := by
  rw [← WithZero.exp_zero, WithZero.exp_le_exp]
  omega

/-! ### Approximation -/

/-- An element close to `y₀` at `P ∈ s` and of order more than `r` at the other places of `s`. -/
private theorem exists_approx_at (s : Finset (Place E K)) {P : Place E K} (hP : P ∈ s) (y₀ : K)
    (r : ℤ) : ∃ y : K, P.v (y - y₀) < WithZero.exp (-r) ∧
      ∀ Q ∈ s, Q ≠ P → Q.v y < WithZero.exp (-r) := by
  classical
  obtain ⟨y, hy⟩ := Place.exists_approximation s (fun Q => if Q = P then y₀ else 0) r
  exact ⟨y, by simpa using hy P hP, fun Q hQ hQP => by simpa [hQP] using hy Q hQ⟩

/-- An element of order one at `P ∈ s`, integral at the other places of `s`. -/
private theorem exists_uniformizer_at (s : Finset (Place E K)) {P : Place E K} (hP : P ∈ s) :
    ∃ z : K, P.v z = WithZero.exp (-1) ∧ ∀ Q ∈ s, Q ≠ P → Q.v z ≤ 1 := by
  obtain ⟨t, ht⟩ := P.exists_uniformizer
  obtain ⟨z, hzP, hzQ⟩ := exists_approx_at s hP t 1
  refine ⟨z, ht ▸ P.v.map_eq_of_sub_lt (ht ▸ hzP), fun Q hQ hQP => ?_⟩
  exact (hzQ Q hQ hQP).le.trans (exp_neg_le_one zero_le_one)

/-- A representative in `O_P` of a residue at `P ∈ s`, of order at least `N` at the other places
of `s`. -/
private theorem exists_residue_rep_at (s : Finset (Place E K)) {P : Place E K} (hP : P ∈ s)
    (r : P.Residue) (N : ℕ) : ∃ y : P.valuationRing,
      Submodule.Quotient.mk (p := P.maximalIdeal.comap P.valuationRing.subtype) y = r ∧
        ∀ Q ∈ s, Q ≠ P → Q.v (y : K) ≤ WithZero.exp (-(N : ℤ)) := by
  obtain ⟨y₀, rfl⟩ := Submodule.Quotient.mk_surjective _ r
  obtain ⟨y, hyP, hyQ⟩ := exists_approx_at s hP (y₀ : K) N
  have hyP1 : P.v (y - y₀) < 1 := hyP.trans_le (exp_neg_le_one (Int.natCast_nonneg N))
  have hy : P.v y ≤ 1 := by
    simpa using (P.v.map_add (y - y₀) y₀).trans (max_le hyP1.le y₀.2)
  refine ⟨⟨y, hy⟩, ?_, fun Q hQ hQP => (hyQ Q hQ hQP).le⟩
  rw [Submodule.Quotient.eq, Submodule.mem_comap]
  exact hyP1

/-! ### Values of combinations with coefficients in `E[x]` -/

section Combination

variable {P : Place E K} {x : K} {ι : Type*} [Fintype ι]

/-- If `x` is integral at `P` and every `g j` has value at most `γ`, then so has
`∑ q_j(x) g_j`. -/
private theorem v_sum_aeval_mul_le (hx : P.v x ≤ 1) (q : ι → E[X]) {g : ι → K}
    {γ : WithZero (Multiplicative ℤ)} (hg : ∀ j, P.v (g j) ≤ γ) :
    P.v (∑ j, aeval x (q j) * g j) ≤ γ :=
  P.v.map_sum_le fun j _ => by
    rw [map_mul]
    exact (mul_le_of_le_one_left' (valuation_aeval_le_one P.v P.trivial_on hx _)).trans (hg j)

/-- If the `q j` have zero constant term and the `g j` are integral at `P`, then
`∑ q_j(x) g_j` has value at most `P.v x`. -/
private theorem v_sum_aeval_mul_le_v (hx : P.v x ≤ 1) {q : ι → E[X]}
    (hq : ∀ j, (q j).coeff 0 = 0) {g : ι → K} (hg : ∀ j, P.v (g j) ≤ 1) :
    P.v (∑ j, aeval x (q j) * g j) ≤ P.v x := by
  have : ∑ j, aeval x (q j) * g j = x * ∑ j, aeval x (q j).divX * g j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [aeval_eq_coeff_zero_add x (q j), hq j, map_zero, zero_add, mul_assoc]
  rw [this, map_mul]
  exact mul_le_of_le_one_right' (v_sum_aeval_mul_le hx _ hg)

/-- Let `x` have a zero at `P` and let the `y j ∈ O_P` have linearly independent residues.  If
some `q j` has nonzero constant term, then `∑ q_j(x) y_j` is a unit at `P`. -/
private theorem v_sum_aeval_mul_eq_one (hx : P.v x < 1) (y : ι → P.valuationRing)
    (hy : LinearIndependent E fun j =>
      Submodule.Quotient.mk (p := P.maximalIdeal.comap P.valuationRing.subtype) (y j))
    {q : ι → E[X]} (hq : ∃ j, (q j).coeff 0 ≠ 0) :
    P.v (∑ j, aeval x (q j) * (y j : K)) = 1 := by
  -- the sum is `S₀ + x * (…)`, where `S₀ = ∑ q_j(0) y_j` has nonzero residue
  set S₀ : P.valuationRing := ∑ j, (q j).coeff 0 • y j
  have hsplit : ∑ j, aeval x (q j) * (y j : K) =
      (S₀ : K) + x * ∑ j, aeval x (q j).divX * (y j : K) := by
    rw [Submodule.coe_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Submodule.coe_smul, Algebra.smul_def, aeval_eq_coeff_zero_add x]
    ring
  have hS₀ : P.v (S₀ : K) = 1 := by
    refine le_antisymm S₀.2 (not_lt.mp fun h => ?_)
    obtain ⟨j, hj⟩ := hq
    have h0 := P.residue_mk_eq_zero.mpr h
    simp only [S₀, ← Submodule.mkQ_apply, map_sum, map_smul] at h0
    exact hj (linearIndependent_iff'.mp hy Finset.univ _ h0 j (Finset.mem_univ _))
  have hrest : P.v (x * ∑ j, aeval x (q j).divX * (y j : K)) < 1 := by
    rw [map_mul]
    exact (mul_le_of_le_one_right' (v_sum_aeval_mul_le hx.le _ fun j => (y j).2)).trans_lt hx
  rw [hsplit, Valuation.map_add_eq_of_lt_left _ (hS₀ ▸ hrest), hS₀]

end Combination

/-- A sum is nonzero if one of its terms has nonzero value, larger than the values of all the other
terms. -/
private theorem sum_ne_zero_of_v_lt (P : Place E K) {ι : Type*} [Fintype ι]
    (f : ι → K) (i₀ : ι) (h0 : P.v (f i₀) ≠ 0) (h : ∀ i ≠ i₀, P.v (f i) < P.v (f i₀)) :
    ∑ i, f i ≠ 0 := by
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  intro hsum
  have := P.v.map_add_eq_of_lt_left
    (P.v.map_sum_lt (s := Finset.univ.erase i₀) h0 fun i hi => h i (Finset.ne_of_mem_erase hi))
  rw [hsum, map_zero] at this
  exact h0 this.symm

/-! ### The independent family -/

/-- The key step.  Suppose that `x` has a zero of order `e P ≤ N` at each `P ∈ s`, that `z P` has
order one at `P` and is integral at the other places of `s`, and that the `y P j ∈ O_P` have
linearly independent residues at `P` and order at least `N` at the other places of `s`.  Then a
combination `∑ q_{P,a,j}(x) z_P ^ a y_{P,j}` (`a < e P`) in which some coefficient has nonzero
constant term is nonzero. -/
private theorem sum_aeval_mul_ne_zero {s : Finset (Place E K)} {x : K} {e : s → ℕ} {N : ℕ}
    {z : s → K} {n : s → ℕ} {y : ∀ P : s, Fin (n P) → P.1.valuationRing}
    (hx : ∀ P : s, P.1.v x = WithZero.exp (-(e P : ℤ))) (heN : ∀ P, e P ≤ N)
    (hzP : ∀ P : s, P.1.v (z P) = WithZero.exp (-1)) (hzQ : ∀ P Q : s, Q ≠ P → Q.1.v (z P) ≤ 1)
    (hy : ∀ P : s, LinearIndependent E fun j =>
      Submodule.Quotient.mk (p := P.1.maximalIdeal.comap P.1.valuationRing.subtype) (y P j))
    (hyQ : ∀ (P : s) j (Q : s), Q ≠ P → Q.1.v (y P j : K) ≤ WithZero.exp (-(N : ℤ)))
    (q : (Σ i : (Σ P : s, Fin (e P)), Fin (n i.1)) → E[X]) (hq : ∃ i, (q i).coeff 0 ≠ 0) :
    ∑ i, aeval x (q i) * (z i.1.1 ^ (i.1.2 : ℕ) * (y i.1.1 i.2 : K)) ≠ 0 := by
  classical
  obtain ⟨⟨⟨P, a₀⟩, j₀⟩, hq₀⟩ := hq
  -- the smallest exponent `c` at `P` carrying a coefficient with nonzero constant term
  let A : Finset (Fin (e P)) := {a | ∃ j, (q ⟨⟨P, a⟩, j⟩).coeff 0 ≠ 0}
  have hA : A.Nonempty := ⟨a₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j₀, hq₀⟩⟩
  set c := A.min' hA
  have hc : ∃ j, (q ⟨⟨P, c⟩, j⟩).coeff 0 ≠ 0 := (Finset.mem_filter.mp (A.min'_mem hA)).2
  have hbelow : ∀ a < c, ∀ j, (q ⟨⟨P, a⟩, j⟩).coeff 0 = 0 := fun a ha j => by
    by_contra h
    exact (A.min'_le a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, h⟩)).not_gt ha
  have hce : (c : ℕ) < e P := c.2
  have hx1 : P.1.v x < 1 := by
    rw [hx, ← WithZero.exp_zero, WithZero.exp_lt_exp]
    omega
  have hzpow : ∀ a : ℕ, P.1.v (z P ^ a) = WithZero.exp (-(a : ℤ)) := fun a => by
    rw [map_pow, hzP, ← WithZero.exp_nsmul, nsmul_eq_mul, mul_neg_one]
  -- group the terms by `(Q, a)`: at `P`, the group `(P, c)` has value `exp (-c)`, the others less
  have hmain : P.1.v (∑ j, aeval x (q ⟨⟨P, c⟩, j⟩) * (z P ^ (c : ℕ) * (y P j : K))) =
      WithZero.exp (-(c : ℤ)) := by
    simp_rw [mul_left_comm _ (z P ^ (c : ℕ)), ← Finset.mul_sum]
    rw [map_mul, hzpow, v_sum_aeval_mul_eq_one hx1 (y P) (hy P) hc, mul_one]
  rw [Fintype.sum_sigma]
  refine sum_ne_zero_of_v_lt P.1 _ ⟨P, c⟩ (hmain ▸ WithZero.exp_ne_zero) ?_
  rintro ⟨Q, a⟩ hne
  dsimp only
  rw [hmain]
  refine lt_of_le_of_lt ?_ (WithZero.exp_lt_exp.mpr (show -((c : ℤ) + 1) < -(c : ℤ) by omega))
  by_cases hQP : Q = P
  · subst Q
    have hac : a ≠ c := by
      rintro rfl
      exact hne rfl
    rcases lt_or_gt_of_ne hac with hlt | hgt
    · -- a smaller exponent: all coefficients have zero constant term
      refine (v_sum_aeval_mul_le_v hx1.le (hbelow a hlt) fun j => ?_).trans ?_
      · rw [map_mul, hzpow]
        exact mul_le_one' (exp_neg_le_one (Int.natCast_nonneg _)) (y P j).2
      · rw [hx, WithZero.exp_le_exp]
        omega
    · -- a larger exponent
      have : (c : ℕ) < a := hgt
      refine v_sum_aeval_mul_le hx1.le _ fun j => ?_
      rw [map_mul, hzpow]
      exact (mul_le_of_le_one_right' (y P j).2).trans (WithZero.exp_le_exp.mpr (by omega))
  · -- another place: the factors `y Q j` have large order at `P`
    refine v_sum_aeval_mul_le hx1.le _ fun j => ?_
    rw [map_mul, map_pow]
    refine (mul_le_of_le_one_left' (pow_le_one' (hzQ Q P (Ne.symm hQP)) _)).trans
      ((hyQ Q j P (Ne.symm hQP)).trans (WithZero.exp_le_exp.mpr ?_))
    have := heN P
    omega

/-- **Stichtenoth, Theorem 1.4.11, first half.** For `x ≠ 0` and a finite set `s` of zeros of
`x`, `∑_{P ∈ s} ord_P(x) deg P ≤ [K : E(x)]`. -/
theorem sum_ord_mul_deg_le (hK : IsFunctionField E K) {x : K} (hx0 : x ≠ 0)
    (s : Finset (Place E K)) (hs : ∀ P ∈ s, P.v x < 1) [FiniteDimensional E⟮x⟯ K] :
    ∑ P ∈ s, P.ord x * P.deg ≤ Module.finrank E⟮x⟯ K := by
  classical
  let e : s → ℕ := fun P => (P.1.ord x).toNat
  have hord : ∀ P : s, P.1.ord x = e P := fun P =>
    (Int.toNat_of_nonneg ((P.1.v_lt_one_iff hx0).mp (hs P P.2)).le).symm
  have := fun P : Place E K => P.finiteDimensional_residue hK
  choose z hzP hzQ using fun P : s => exists_uniformizer_at s P.2
  choose y hy hyQ using fun (P : s) (j : Fin P.1.deg) =>
    exists_residue_rep_at s P.2 (Module.finBasis E P.1.Residue j) (∑ P, e P)
  have hli : LinearIndependent E⟮x⟯ fun i : Σ i : (Σ P : s, Fin (e P)), Fin i.1.1.deg =>
      z i.1.1 ^ (i.1.2 : ℕ) * (y i.1.1 i.2 : K) := by
    refine (LinearIndependent.iff_fractionRing (Algebra.adjoin E {x}) E⟮x⟯).mp
      (linearIndependent_of_forall_coeff_zero_ne hx0 _ fun fs q ⟨i, hi, hqi⟩ hsum => ?_)
    -- extend the coefficients by zero
    refine sum_aeval_mul_ne_zero (q := fun i => if i ∈ fs then q i else 0)
      (fun P => by rw [P.1.v_eq_exp_ord hx0, hord])
      (fun P => Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ P)) hzP
      (fun P Q hQP => hzQ P Q Q.2 fun h => hQP (Subtype.ext h))
      (fun P => by simp only [hy]; exact (Module.finBasis E P.1.Residue).linearIndependent)
      (fun P j Q hQP => hyQ P j Q Q.2 fun h => hQP (Subtype.ext h))
      ⟨i, by simpa [hi] using hqi⟩ ?_
    rw [← hsum]
    simp [apply_ite (aeval x), ite_mul, Finset.sum_ite_mem]
  have hcard := hli.fintype_card_le_finrank
  simp only [Fintype.card_sigma, Fintype.card_fin, Fintype.sum_sigma, Finset.sum_const,
    Finset.card_univ, smul_eq_mul] at hcard
  rw [← Finset.sum_coe_sort s]
  simp_rw [hord]
  exact_mod_cast hcard

end MaximalLinearCombinations.Weil
