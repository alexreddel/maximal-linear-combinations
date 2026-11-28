module

public import MaximalLinearCombinations.Extension
public import MaximalLinearCombinations.HighDegree.PointSuffices
public import MaximalLinearCombinations.HighDegree.RationalCount
public import MaximalLinearCombinations.HighDegree.SubfieldCount

/-!
# A good point exists when the forbidden curves do not cover the plane

Let `k` have `q` elements, let `N = d (d + 1) / 2`, and let
`E` be the extension of `k` of degree `N`, with `Q = q ^ N` elements.  The points `(a, b, 1)` of
`E` that are not good lie on a geometrically irreducible form over `k` of degree less than `d`,
or on a nonzero form of degree `e` over a subfield with `q ^ g` elements, where `g ≥ 2` divides
`N` and `g e ≤ d`.  The two counts bound the number of such points.

`CountIneq q d I` is the resulting numerical inequality, in which `I m` is any upper bound for
the number of geometrically irreducible forms of degree `m` over `k`.  It says that the bad
points number fewer than `Q²`.  `existsGoodPoint_of_countIneq` shows that, given the point bound
and this inequality, a good point exists.
-/

@[expose] public section

open MvPolynomial Finset

namespace MaximalLinearCombinations

/-- The numerical inequality saying that the forbidden curves do not cover the affine plane over
the extension of degree `d (d + 1) / 2`.  Here `I m` bounds the number of geometrically
irreducible forms of degree `m`. -/
def CountIneq (q d : ℕ) (I : ℕ → ℕ) : Prop :=
  (q ^ (d + 1).choose 2 - 1) * ∑ m ∈ Finset.Icc 1 (d - 1),
      I m * (q ^ (d + 1).choose 2 + 1 + (m - 1) * (m - 2) * q ^ (((d + 1).choose 2 + 1) / 2)) +
    (q - 1) * ∑ g ∈ ((d + 1).choose 2).divisors.filter (2 ≤ ·), ∑ e ∈ Finset.Icc 1 (d / g),
      (∑ i ∈ Finset.range ((e + 2).choose 2), (q ^ g) ^ i) * (e * (q ^ (d + 1).choose 2) ^ 2) <
    (q - 1) * (q ^ (d + 1).choose 2 - 1) * (q ^ (d + 1).choose 2) ^ 2

/-- **Existence of a good point.** Given the point bound and the counting inequality, a good
point for degree `d` exists. -/
theorem existsGoodPoint_of_countIneq (k : Type*) [Field k] [Fintype k] (hHW : PointBound k)
    {d : ℕ} (hd : 2 ≤ d) (I : ℕ → ℕ) (hI : ∀ m, (irrForms k m).card ≤ I m)
    (hineq : CountIneq (Fintype.card k) d I) : ExistsGoodPoint k d := by
  classical
  set N := (d + 1).choose 2 with hN
  have hN0 : N ≠ 0 := (Nat.choose_pos (by omega)).ne'
  obtain ⟨E, _, _, _, -, hE, -⟩ := exists_extension_of_finrank k N hN0
  have : Finite E := Module.finite_of_finite k
  have := Fintype.ofFinite E
  set q := Fintype.card k
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hQ : Fintype.card E = q ^ N := by rw [Module.card_eq_pow_finrank (K := k) (V := E), hE]
  set Q := Fintype.card E
  set s := q ^ ((N + 1) / 2) with hs
  have hQs : Q ≤ s ^ 2 := by
    rw [hQ, hs, ← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  -- the points lying on a forbidden curve
  let U : Finset (E × E) := (Finset.Icc 1 (d - 1)).biUnion (fun m => badIrr k m) ∪
    (N.divisors.filter (2 ≤ ·)).biUnion fun g =>
      (Finset.Icc 1 (d / g)).biUnion fun e => badSub k g e
  have h2 : ∀ m, (badIrr k m : Finset (E × E)).card * (q - 1) ≤
      I m * (Q + 1 + (m - 1) * (m - 2) * s) := fun m =>
    (card_badIrr_mul_le hHW m hQs).trans (Nat.mul_le_mul_right _ (hI m))
  have h3 : ∀ g ∈ N.divisors.filter (2 ≤ ·), ∀ e,
      (badSub k g e : Finset (E × E)).card * (Q - 1) ≤
        (∑ i ∈ Finset.range ((e + 2).choose 2), (q ^ g) ^ i) * (e * Q ^ 2) := fun g hg e => by
    have hg2 : 2 ≤ g := (Finset.mem_filter.mp hg).2
    have h := card_badSub_mul_le (k := k) (E := E) (g := g) (e := e) (by omega)
    rwa [Nat.card_eq_fintype_card] at h
  have hcard : U.card < Q ^ 2 := by
    have hA : (∑ m ∈ Finset.Icc 1 (d - 1), (badIrr k m : Finset (E × E)).card) * (q - 1) ≤
        ∑ m ∈ Finset.Icc 1 (d - 1), I m * (Q + 1 + (m - 1) * (m - 2) * s) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun m _ => h2 m
    have hB : (∑ g ∈ N.divisors.filter (2 ≤ ·), ∑ e ∈ Finset.Icc 1 (d / g),
        (badSub k g e : Finset (E × E)).card) * (Q - 1) ≤
        ∑ g ∈ N.divisors.filter (2 ≤ ·), ∑ e ∈ Finset.Icc 1 (d / g),
          (∑ i ∈ Finset.range ((e + 2).choose 2), (q ^ g) ^ i) * (e * Q ^ 2) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun g hg => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun e _ => h3 g hg e
    have hUle : U.card ≤ (∑ m ∈ Finset.Icc 1 (d - 1), (badIrr k m : Finset (E × E)).card) +
        ∑ g ∈ N.divisors.filter (2 ≤ ·), ∑ e ∈ Finset.Icc 1 (d / g),
          (badSub k g e : Finset (E × E)).card := by
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_biUnion_le ?_)
      exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun g _ => Finset.card_biUnion_le)
    rw [CountIneq, ← hN, ← hQ, ← hs] at hineq
    refine lt_of_mul_lt_mul_left ?_ (Nat.zero_le ((q - 1) * (Q - 1)))
    calc (q - 1) * (Q - 1) * U.card
        ≤ (q - 1) * (Q - 1) * ((∑ m ∈ Finset.Icc 1 (d - 1), (badIrr k m : Finset (E × E)).card) +
          ∑ g ∈ N.divisors.filter (2 ≤ ·), ∑ e ∈ Finset.Icc 1 (d / g),
            (badSub k g e : Finset (E × E)).card) := Nat.mul_le_mul_left _ hUle
      _ = (Q - 1) * ((∑ m ∈ Finset.Icc 1 (d - 1), (badIrr k m : Finset (E × E)).card) * (q - 1)) +
          (q - 1) * ((∑ g ∈ N.divisors.filter (2 ≤ ·), ∑ e ∈ Finset.Icc 1 (d / g),
            (badSub k g e : Finset (E × E)).card) * (Q - 1)) := by ring
      _ ≤ (Q - 1) * ∑ m ∈ Finset.Icc 1 (d - 1), I m * (Q + 1 + (m - 1) * (m - 2) * s) +
          (q - 1) * ∑ g ∈ N.divisors.filter (2 ≤ ·), ∑ e ∈ Finset.Icc 1 (d / g),
            (∑ i ∈ Finset.range ((e + 2).choose 2), (q ^ g) ^ i) * (e * Q ^ 2) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hA) (Nat.mul_le_mul_left _ hB)
      _ < (q - 1) * (Q - 1) * Q ^ 2 := hineq
  obtain ⟨p, hp⟩ : ∃ p, p ∉ U := by
    by_contra hcon
    push Not at hcon
    rw [Finset.eq_univ_iff_forall.mpr hcon, Finset.card_univ, Fintype.card_prod, sq] at hcard
    exact lt_irrefl _ hcard
  refine ⟨E, inferInstance, inferInstance, inferInstance, ![p.1, p.2, 1], hE, ⟨?_, ?_⟩⟩
  · intro m hm0 hmd F hF hirr hFP
    refine hp (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
      ⟨m, Finset.mem_Icc.mpr ⟨hm0, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, F, hF, hirr, hFP⟩⟩))
  · intro g e hg hgn he0 hge H hH0 hHh hHf hHP
    rw [hE] at hgn
    have hgpos : 0 < g := by omega
    refine hp (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨g,
      Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hgn, hN0⟩, hg⟩, Finset.mem_biUnion.mpr ⟨e,
        Finset.mem_Icc.mpr ⟨he0, (Nat.le_div_iff_mul_le hgpos).mpr (by rw [mul_comm]; exact hge)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, H, hH0, hHh, hHf, hHP⟩⟩⟩))

end MaximalLinearCombinations
