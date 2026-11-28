module

public import MaximalLinearCombinations.HighDegree.Arithmetic

/-!
# Bounds for the two sums in the counting inequality

For `d ≥ 5`, `N = d (d + 1) / 2` and `q ≥ 2`:

* `exponent_le`: for every admissible pair `(g, e)` (with `g ≥ 2` dividing `N` and `g e ≤ d`),
  the number of forms of degree `e` over the field with `q ^ g` elements is at most about
  `q ^ (N - d)`; precisely `g ((e + 2).choose 2 - 1) ≤ N - d`.
* `two_mul_sum_subfield_le`: the sum over the forms over subfields is at most
  `q ^ (N - d) Q² d³ / 2`.
* `sum_irr_le`: the sum over the forms over the base field is at most
  `(q ^ N + 2 q ^ (N - d)) (Q + 1 + (d - 2) (d - 3) s)`.
-/

@[expose] public section

namespace MaximalLinearCombinations

/-- `2 N = (d + 1) d` for `N = (d + 1).choose 2`. -/
theorem two_mul_choose_succ_two (d : ℕ) : 2 * (d + 1).choose 2 = (d + 1) * d := by
  rcases d with _ | d
  · rfl
  · exact two_mul_choose_two d

private theorem exponent_le_small :
    ∀ d ∈ Finset.Icc 5 7, ∀ g ∈ ((d + 1).choose 2).divisors.filter (2 ≤ ·),
      ∀ e ∈ Finset.Icc 1 (d / g), g * ((e + 2).choose 2 - 1) ≤ (d + 1).choose 2 - d := by
  decide

/-- For an admissible pair `(g, e)`, `g ((e + 2).choose 2 - 1) ≤ N - c d` once `4 c + 4 ≤ d`. -/
private theorem exponent_le_sub_mul {c d g e : ℕ} (hd : 4 * c + 4 ≤ d)
    (hg : g ∈ ((d + 1).choose 2).divisors.filter (2 ≤ ·)) (he : e ∈ Finset.Icc 1 (d / g)) :
    g * ((e + 2).choose 2 - 1) ≤ (d + 1).choose 2 - c * d := by
  have hg2 : 2 ≤ g := (Finset.mem_filter.mp hg).2
  obtain ⟨he1, he2⟩ := Finset.mem_Icc.mp he
  have hge : e * g ≤ d := (Nat.le_div_iff_mul_le (by omega)).mp he2
  have h2e : 2 * e ≤ d := by nlinarith
  have he' : 2 * ((e + 2).choose 2 - 1) = e * e + 3 * e := by
    rw [Nat.mul_sub, two_mul_choose_two]
    ring_nf
    omega
  have hN : 2 * ((d + 1).choose 2 - c * d) = (d + 1) * d - 2 * (c * d) := by
    rw [Nat.mul_sub, two_mul_choose_succ_two]
  suffices h : 2 * (g * ((e + 2).choose 2 - 1)) ≤ 2 * ((d + 1).choose 2 - c * d) by omega
  calc 2 * (g * ((e + 2).choose 2 - 1)) = g * (e * e + 3 * e) := by rw [← he']; ring
    _ ≤ d * (e + 3) := by nlinarith
    _ ≤ 2 * ((d + 1).choose 2 - c * d) := by
      rw [hN]
      exact Nat.le_sub_of_add_le (by nlinarith)

/-- For an admissible pair `(g, e)` in degree `d ≥ 5`, `g ((e + 2).choose 2 - 1) ≤ N - d`. -/
theorem exponent_le {d : ℕ} (hd : 5 ≤ d) {g e : ℕ}
    (hg : g ∈ ((d + 1).choose 2).divisors.filter (2 ≤ ·)) (he : e ∈ Finset.Icc 1 (d / g)) :
    g * ((e + 2).choose 2 - 1) ≤ (d + 1).choose 2 - d := by
  by_cases hd7 : d ≤ 7
  · exact exponent_le_small d (Finset.mem_Icc.mpr ⟨hd, hd7⟩) g hg e he
  · simpa using exponent_le_sub_mul (c := 1) (by omega) hg he

/-- If `g ((e + 2).choose 2 - 1) ≤ X` for every admissible pair `(g, e)`, the sum over the forms
over subfields is at most `q ^ X Q² d³ / 2`. -/
theorem two_mul_sum_subfield_le_of_exponent {q d X : ℕ} (hq : 2 ≤ q)
    (hX : ∀ g ∈ ((d + 1).choose 2).divisors.filter (2 ≤ ·), ∀ e ∈ Finset.Icc 1 (d / g),
      g * ((e + 2).choose 2 - 1) ≤ X) (Q : ℕ) :
    2 * ∑ g ∈ ((d + 1).choose 2).divisors.filter (2 ≤ ·), ∑ e ∈ Finset.Icc 1 (d / g),
        (∑ i ∈ Finset.range ((e + 2).choose 2), (q ^ g) ^ i) * (e * Q ^ 2) ≤
      q ^ X * Q ^ 2 * d ^ 3 := by
  have hterm : ∀ g ∈ ((d + 1).choose 2).divisors.filter (2 ≤ ·), ∀ e ∈ Finset.Icc 1 (d / g),
      (∑ i ∈ Finset.range ((e + 2).choose 2), (q ^ g) ^ i) * (e * Q ^ 2) ≤
        2 * q ^ X * Q ^ 2 * e := by
    intro g hg e he
    have hg2 : 2 ≤ g := (Finset.mem_filter.mp hg).2
    have hx : 2 ≤ q ^ g := hq.trans (Nat.le_self_pow (by omega) q)
    have hgeom := geomSum_le_two_mul hx (h := (e + 2).choose 2) (Nat.choose_pos (by omega))
    have hpow : (q ^ g) ^ ((e + 2).choose 2 - 1) ≤ q ^ X := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by omega) (hX g hg e he)
    calc (∑ i ∈ Finset.range ((e + 2).choose 2), (q ^ g) ^ i) * (e * Q ^ 2)
        ≤ 2 * (q ^ g) ^ ((e + 2).choose 2 - 1) * (e * Q ^ 2) := Nat.mul_le_mul_right _ hgeom
      _ ≤ 2 * q ^ X * (e * Q ^ 2) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow)
      _ = 2 * q ^ X * Q ^ 2 * e := by ring
  have hsum : ∑ g ∈ ((d + 1).choose 2).divisors.filter (2 ≤ ·), ∑ e ∈ Finset.Icc 1 (d / g),
        (∑ i ∈ Finset.range ((e + 2).choose 2), (q ^ g) ^ i) * (e * Q ^ 2) ≤
      2 * q ^ X * Q ^ 2 *
        ∑ g ∈ ((d + 1).choose 2).divisors.filter (2 ≤ ·), ∑ e ∈ Finset.Icc 1 (d / g), e := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun g hg => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun e he => hterm g hg e he
  have h4 := four_mul_sum_pairs_le ((d + 1).choose 2) d
  calc 2 * ∑ g ∈ ((d + 1).choose 2).divisors.filter (2 ≤ ·), ∑ e ∈ Finset.Icc 1 (d / g),
        (∑ i ∈ Finset.range ((e + 2).choose 2), (q ^ g) ^ i) * (e * Q ^ 2)
      ≤ 2 * (2 * q ^ X * Q ^ 2 *
        ∑ g ∈ ((d + 1).choose 2).divisors.filter (2 ≤ ·), ∑ e ∈ Finset.Icc 1 (d / g), e) :=
        Nat.mul_le_mul_left _ hsum
    _ = q ^ X * Q ^ 2 *
        (4 * ∑ g ∈ ((d + 1).choose 2).divisors.filter (2 ≤ ·), ∑ e ∈ Finset.Icc 1 (d / g), e) := by
        ring
    _ ≤ q ^ X * Q ^ 2 * d ^ 3 := Nat.mul_le_mul_left _ h4

/-- The sum over the forms over subfields is at most `q ^ (N - d) Q² d³ / 2`. -/
theorem two_mul_sum_subfield_le {q d : ℕ} (hq : 2 ≤ q) (hd : 5 ≤ d) (Q : ℕ) :
    2 * ∑ g ∈ ((d + 1).choose 2).divisors.filter (2 ≤ ·), ∑ e ∈ Finset.Icc 1 (d / g),
        (∑ i ∈ Finset.range ((e + 2).choose 2), (q ^ g) ^ i) * (e * Q ^ 2) ≤
      q ^ ((d + 1).choose 2 - d) * Q ^ 2 * d ^ 3 :=
  two_mul_sum_subfield_le_of_exponent hq (fun _ hg _ he => exponent_le hd hg he) Q

/-- For `d ≥ 12` the exponent bound improves to `N - 2 d`. -/
theorem exponent_le_sub_two_mul {d : ℕ} (hd : 12 ≤ d) {g e : ℕ}
    (hg : g ∈ ((d + 1).choose 2).divisors.filter (2 ≤ ·)) (he : e ∈ Finset.Icc 1 (d / g)) :
    g * ((e + 2).choose 2 - 1) ≤ (d + 1).choose 2 - 2 * d :=
  exponent_le_sub_mul (by omega) hg he

/-- The sum over the forms over the base field, with the trivial count of irreducible forms. -/
theorem sum_irr_le {q d : ℕ} (hq : 2 ≤ q) (hd : 2 ≤ d) (Q s : ℕ) :
    ∑ m ∈ Finset.Icc 1 (d - 1), (q ^ (m + 2).choose 2 - 1) * (Q + 1 + (m - 1) * (m - 2) * s) ≤
      (q ^ (d + 1).choose 2 + 2 * q ^ ((d + 1).choose 2 - d)) *
        (Q + 1 + (d - 2) * (d - 3) * s) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 2 := ⟨d - 2, by omega⟩
  have hN : (n + 2 + 1).choose 2 = (n + 2).choose 2 + (n + 2) := choose_two_succ n
  have hterm : ∀ m ∈ Finset.Icc 1 (n + 2 - 1),
      (q ^ (m + 2).choose 2 - 1) * (Q + 1 + (m - 1) * (m - 2) * s) ≤
        q ^ (m + 2).choose 2 * (Q + 1 + (n + 2 - 2) * (n + 2 - 3) * s) := by
    intro m hm
    have hm2 := (Finset.mem_Icc.mp hm).2
    refine Nat.mul_le_mul (Nat.sub_le _ _) ?_
    refine Nat.add_le_add_left (Nat.mul_le_mul_right _ ?_) _
    exact Nat.mul_le_mul (by omega) (by omega)
  have hsum : ∑ m ∈ Finset.Icc 1 (n + 2 - 1), q ^ (m + 2).choose 2 ≤
      q ^ (n + 2 + 1).choose 2 + 2 * q ^ ((n + 2 + 1).choose 2 - (n + 2)) := by
    rw [show n + 2 - 1 = n + 1 from rfl, Finset.sum_Icc_succ_top (by omega), hN,
      Nat.add_sub_cancel]
    have h := sum_pow_choose_le hq n
    omega
  calc ∑ m ∈ Finset.Icc 1 (n + 2 - 1),
        (q ^ (m + 2).choose 2 - 1) * (Q + 1 + (m - 1) * (m - 2) * s)
      ≤ ∑ m ∈ Finset.Icc 1 (n + 2 - 1),
        q ^ (m + 2).choose 2 * (Q + 1 + (n + 2 - 2) * (n + 2 - 3) * s) :=
        Finset.sum_le_sum hterm
    _ = (∑ m ∈ Finset.Icc 1 (n + 2 - 1), q ^ (m + 2).choose 2) *
        (Q + 1 + (n + 2 - 2) * (n + 2 - 3) * s) := (Finset.sum_mul _ _ _).symm
    _ ≤ _ := Nat.mul_le_mul_right _ hsum

end MaximalLinearCombinations
