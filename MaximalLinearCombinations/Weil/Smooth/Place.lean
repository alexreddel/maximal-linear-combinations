module

public import MaximalLinearCombinations.Weil.Smooth.Existence

/-!
# Basic facts about places

For a place `P` of `K/E` (a normalised valuation `P.v : K → ℤᵐ⁰`, trivial on `E`) we define the
order `P.ord x = -log (P.v x)`, so that `P.v x = exp (-P.ord x)` for `x ≠ 0`, and prove:

* the order is additive on products;
* `P` has a uniformiser, an element of order one;
* a place is determined by its valuation ring (`Place.eq_of_le`);
* two distinct places can be separated: some element is regular at one and has a pole at the
  other (`Place.exists_v_lt_one_one_lt_v`).
-/

@[expose] public section

namespace MaximalLinearCombinations.Weil

variable {E K : Type*} [Field E] [Field K] [Algebra E K]

namespace Place

variable (P : Place E K)

theorem v_algebraMap_le_one (a : E) : P.v (algebraMap E K a) ≤ 1 := by
  by_cases ha : a = 0
  · simp [ha]
  · exact (P.trivial_on a ha).le

theorem v_ne_zero {x : K} (hx : x ≠ 0) : P.v x ≠ 0 := (P.v.ne_zero_iff).mpr hx

theorem v_pos {x : K} (hx : x ≠ 0) : 0 < P.v x := zero_lt_iff.mpr (P.v_ne_zero hx)

/-- The order of `x` at `P`: `P.v x = exp (-P.ord x)` for `x ≠ 0`. -/
noncomputable def ord (x : K) : ℤ := -WithZero.log (P.v x)

theorem v_eq_exp_ord {x : K} (hx : x ≠ 0) : P.v x = WithZero.exp (-P.ord x) := by
  rw [ord, neg_neg, WithZero.exp_log (P.v_ne_zero hx)]

theorem ord_mul {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) : P.ord (x * y) = P.ord x + P.ord y := by
  rw [ord, ord, ord, map_mul, WithZero.log_mul (P.v_ne_zero hx) (P.v_ne_zero hy), neg_add]

theorem ord_inv (x : K) : P.ord x⁻¹ = -P.ord x := by
  rw [ord, ord, map_inv₀, WithZero.log_inv]

theorem ord_zpow (x : K) (n : ℤ) : P.ord (x ^ n) = n * P.ord x := by
  rw [ord, ord, map_zpow₀, WithZero.log_zpow, smul_eq_mul, mul_neg]

theorem ord_pow (x : K) (n : ℕ) : P.ord (x ^ n) = n * P.ord x := by
  rw [← zpow_natCast, ord_zpow]

theorem ord_one : P.ord 1 = 0 := by simp [ord]

theorem ord_algebraMap {a : E} (ha : a ≠ 0) : P.ord (algebraMap E K a) = 0 := by
  rw [ord, P.trivial_on a ha]
  simp

theorem v_le_exp_iff {x : K} (hx : x ≠ 0) (n : ℤ) : P.v x ≤ WithZero.exp n ↔ -n ≤ P.ord x := by
  rw [P.v_eq_exp_ord hx, WithZero.exp_le_exp, neg_le]

theorem v_lt_exp_iff {x : K} (hx : x ≠ 0) (n : ℤ) : P.v x < WithZero.exp n ↔ -n < P.ord x := by
  rw [P.v_eq_exp_ord hx, WithZero.exp_lt_exp, neg_lt]

theorem v_le_one_iff {x : K} (hx : x ≠ 0) : P.v x ≤ 1 ↔ 0 ≤ P.ord x := by
  simpa using P.v_le_exp_iff hx 0

theorem v_lt_one_iff {x : K} (hx : x ≠ 0) : P.v x < 1 ↔ 0 < P.ord x := by
  simpa using P.v_lt_exp_iff hx 0

theorem v_le_v_iff {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) : P.v x ≤ P.v y ↔ P.ord y ≤ P.ord x := by
  rw [P.v_eq_exp_ord hx, P.v_eq_exp_ord hy, WithZero.exp_le_exp, neg_le_neg_iff]

/-- A uniformiser: an element of order one. -/
theorem exists_uniformizer : ∃ t : K, P.v t = WithZero.exp (-1) := P.surjective _

theorem exists_ord_eq_one : ∃ t : K, t ≠ 0 ∧ P.ord t = 1 := by
  obtain ⟨t, ht⟩ := P.exists_uniformizer
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [map_zero] at ht
    exact WithZero.exp_ne_zero ht.symm
  refine ⟨t, ht0, ?_⟩
  rw [P.v_eq_exp_ord ht0, WithZero.exp_inj, neg_inj] at ht
  exact ht

/-- Every element of value one at `P` has value one at any place whose valuation ring contains
that of `P`. -/
private theorem v_eq_one_of_le {P Q : Place E K} (hle : ∀ x, P.v x ≤ 1 → Q.v x ≤ 1) {u : K}
    (hu : P.v u = 1) : Q.v u = 1 := by
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at hu
  have h1 : Q.v u ≤ 1 := hle u hu.le
  have h2 : Q.v u⁻¹ ≤ 1 := hle u⁻¹ (by rw [map_inv₀, hu, inv_one])
  rw [map_inv₀, inv_le_one₀ (Q.v_pos hu0)] at h2
  exact le_antisymm h1 h2

/-- **A place is determined by its valuation ring.** If every element regular at `P` is regular
at `Q`, then `P = Q`. -/
theorem eq_of_le {P Q : Place E K} (hle : ∀ x, P.v x ≤ 1 → Q.v x ≤ 1) : P = Q := by
  obtain ⟨t, ht0, ht⟩ := P.exists_ord_eq_one
  -- every nonzero `x` is a unit at `P` times a power of `t`
  have hdecomp : ∀ x : K, x ≠ 0 → Q.v x = Q.v t ^ P.ord x := by
    intro x hx
    set u := x * t ^ (-P.ord x) with hu
    have hu0 : u ≠ 0 := mul_ne_zero hx (zpow_ne_zero _ ht0)
    have hord : P.ord u = 0 := by
      rw [hu, P.ord_mul hx (zpow_ne_zero _ ht0), P.ord_zpow, ht]
      ring
    have hPu : P.v u = 1 := by
      rw [P.v_eq_exp_ord hu0, hord, neg_zero, WithZero.exp_zero]
    have hQu := v_eq_one_of_le hle hPu
    have : x = u * t ^ P.ord x := by
      rw [hu, mul_assoc, ← zpow_add₀ ht0, neg_add_cancel, zpow_zero, mul_one]
    calc Q.v x = Q.v (u * t ^ P.ord x) := congrArg Q.v this
      _ = Q.v t ^ P.ord x := by rw [map_mul, hQu, one_mul, map_zpow₀]
  -- the value of `t` at `Q` is `exp (-1)`
  have hQt : Q.v t = WithZero.exp (-1) := by
    obtain ⟨s, hs⟩ := Q.exists_uniformizer
    have hs0 : s ≠ 0 := by
      rintro rfl
      rw [map_zero] at hs
      exact WithZero.exp_ne_zero hs.symm
    have hQt0 : Q.v t ≠ 0 := Q.v_ne_zero ht0
    have hQt1 : Q.v t ≤ 1 := hle t ((P.v_le_one_iff ht0).mpr (by rw [ht]; exact zero_le_one))
    rw [hdecomp s hs0, ← WithZero.exp_log hQt0, ← WithZero.exp_zsmul, WithZero.exp_inj,
      smul_eq_mul] at hs
    have hk : WithZero.log (Q.v t) ≤ 0 := by
      rwa [WithZero.log_le_iff_le_exp hQt0, WithZero.exp_zero]
    have : WithZero.log (Q.v t) = -1 := by
      rcases Int.eq_one_or_neg_one_of_mul_eq_neg_one' hs with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    rw [← WithZero.exp_log hQt0, this]
  ext x
  by_cases hx : x = 0
  · simp [hx]
  · rw [hdecomp x hx, hQt, P.v_eq_exp_ord hx, ← WithZero.exp_zsmul, smul_eq_mul, mul_neg_one]

/-- Two distinct places are separated by an element regular at the first with a pole at the
second. -/
theorem exists_v_le_one_one_lt_v {P Q : Place E K} (hPQ : P ≠ Q) :
    ∃ y : K, P.v y ≤ 1 ∧ 1 < Q.v y := by
  by_contra h
  push Not at h
  exact hPQ (eq_of_le h)

/-- **Stichtenoth, Theorem 1.3.1, step one for two places.** For distinct places `P ≠ Q` there
is an element with a zero at `P` and a pole at `Q`. -/
theorem exists_v_lt_one_one_lt_v {P Q : Place E K} (hPQ : P ≠ Q) :
    ∃ u : K, P.v u < 1 ∧ 1 < Q.v u := by
  obtain ⟨y, hPy, hQy⟩ := exists_v_le_one_one_lt_v hPQ
  obtain ⟨z, hQz, hPz⟩ := exists_v_le_one_one_lt_v hPQ.symm
  have hz0 : z ≠ 0 := by
    rintro rfl
    simp at hPz
  refine ⟨y / z, ?_, ?_⟩
  · rw [map_div₀, div_lt_one₀ (P.v_pos hz0)]
    exact hPy.trans_lt hPz
  · rw [map_div₀, one_lt_div₀ (Q.v_pos hz0)]
    exact hQz.trans_lt hQy

end Place

end MaximalLinearCombinations.Weil
