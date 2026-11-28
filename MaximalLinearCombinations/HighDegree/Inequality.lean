module

public import MaximalLinearCombinations.HighDegree.Bounds
public import MaximalLinearCombinations.HighDegree.Existence

/-!
# The counting inequality over fields with at least three elements

For `q ≥ 3` and every `d ≥ 5`, the counting inequality `CountIneq q d I` holds with the trivial
bound `I m = q ^ dim - 1` for the number of geometrically irreducible forms of degree `m`.

After dividing by `Q³`, the left side is about `1 + (q - 1) d³ / (2 q ^ d)`, which is less than
`q - 1`.  One argument covers all `d ≥ 5`, since the bounds used for the forms over subfields are
uniform in `d`.
-/

@[expose] public section

namespace MaximalLinearCombinations

/-- The abstract inequality behind `countIneq_of_three_le`.  Here `Q₀ + 1` plays the role of
`Q`, `u` of `q ^ (N - d)`, `P` of `q ^ d`, `r + 3` of `q` and `D` of `d³`. -/
private theorem count_ineq_aux {r Q₀ u c s D P A B : ℕ} (hQ : Q₀ + 1 = u * P) (hP : 4 ≤ P)
    (hu : r + 3 ≤ u) (hcs : c * s ≤ u)
    (hA : A ≤ (Q₀ + 1 + 2 * u) * (Q₀ + 1 + 1 + c * s))
    (hB : 2 * B ≤ u * (Q₀ + 1) ^ 2 * D) (hD : (r + 2) * D + 10 ≤ 2 * (r + 1) * P) :
    Q₀ * A + (r + 2) * B < (r + 2) * Q₀ * (Q₀ + 1) ^ 2 := by
  have h0 : Q₀ * (Q₀ + 1 + 1 + u) ≤ (Q₀ + 1) ^ 2 + u * (Q₀ + 1) := by nlinarith [Nat.zero_le u]
  have h1 : Q₀ * A ≤ (Q₀ + 1 + 2 * u) * ((Q₀ + 1) ^ 2 + u * (Q₀ + 1)) := by
    calc Q₀ * A ≤ Q₀ * ((Q₀ + 1 + 2 * u) * (Q₀ + 1 + 1 + c * s)) := Nat.mul_le_mul_left _ hA
      _ ≤ Q₀ * ((Q₀ + 1 + 2 * u) * (Q₀ + 1 + 1 + u)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.add_le_add_left hcs _))
      _ = (Q₀ + 1 + 2 * u) * (Q₀ * (Q₀ + 1 + 1 + u)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h0
  have h2 : 4 * u ≤ Q₀ + 1 := by
    rw [hQ]
    nlinarith
  have h3 : 2 * ((Q₀ + 1 + 2 * u) * ((Q₀ + 1) ^ 2 + u * (Q₀ + 1))) ≤
      2 * (Q₀ + 1) ^ 3 + 7 * (u * (Q₀ + 1) ^ 2) := by
    have := Nat.mul_le_mul_left (u * (Q₀ + 1)) h2
    nlinarith [this]
  have h4 : (r + 2) * (2 * B) + 10 * (u * (Q₀ + 1) ^ 2) ≤ 2 * (r + 1) * (Q₀ + 1) ^ 3 := by
    calc (r + 2) * (2 * B) + 10 * (u * (Q₀ + 1) ^ 2)
        ≤ (r + 2) * (u * (Q₀ + 1) ^ 2 * D) + 10 * (u * (Q₀ + 1) ^ 2) :=
          Nat.add_le_add_right (Nat.mul_le_mul_left _ hB) _
      _ = u * (Q₀ + 1) ^ 2 * ((r + 2) * D + 10) := by ring
      _ ≤ u * (Q₀ + 1) ^ 2 * (2 * (r + 1) * P) := Nat.mul_le_mul_left _ hD
      _ = 2 * (r + 1) * (Q₀ + 1) ^ 2 * (u * P) := by ring
      _ = 2 * (r + 1) * (Q₀ + 1) ^ 3 := by rw [← hQ]; ring
  have h5 : (2 * (r + 2) + 1) * (Q₀ + 1) ^ 2 ≤ 3 * u * (Q₀ + 1) ^ 2 :=
    Nat.mul_le_mul_right _ (by omega)
  have h6 : 1 ≤ (Q₀ + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  nlinarith [h1, h3, h4, h5, h6]

private theorem cube_add_five_le_three_pow {d : ℕ} (hd : 5 ≤ d) : d ^ 3 + 5 ≤ 3 ^ d := by
  induction d, hd using Nat.le_induction with
  | base => norm_num
  | succ d hd ih =>
    have h1 : 5 * d ^ 2 ≤ d ^ 3 := by
      calc 5 * d ^ 2 ≤ d * d ^ 2 := Nat.mul_le_mul_right _ hd
        _ = d ^ 3 := by ring
    have h2 : d ≤ d ^ 2 := by nlinarith
    have h3 : 3 ^ (d + 1) = 3 * 3 ^ d := pow_succ' 3 d
    rw [h3]
    nlinarith [ih, h1, h2]

private theorem sub_mul_sub_le_three_pow {d : ℕ} (hd : 5 ≤ d) :
    (d - 2) * (d - 3) ≤ 3 ^ (d - 3) := by
  induction d, hd using Nat.le_induction with
  | base => norm_num
  | succ d hd ih =>
    obtain ⟨n, rfl⟩ : ∃ n, d = n + 5 := ⟨d - 5, by omega⟩
    have e1 : n + 5 + 1 - 2 = n + 4 := by omega
    have e2 : n + 5 + 1 - 3 = n + 3 := by omega
    have e3 : n + 5 - 2 = n + 3 := by omega
    have e4 : n + 5 - 3 = n + 2 := by omega
    rw [e3, e4] at ih
    have h3 : 3 ^ (n + 3) = 3 * 3 ^ (n + 2) := pow_succ' 3 (n + 2)
    rw [e1, e2, h3]
    nlinarith [ih]

/-- **The counting inequality for `q ≥ 3`**, with the trivial count of irreducible forms. -/
theorem countIneq_of_three_le {q d : ℕ} (hq : 3 ≤ q) (hd : 5 ≤ d) :
    CountIneq q d fun m => q ^ (m + 2).choose 2 - 1 := by
  rw [CountIneq]
  set N := (d + 1).choose 2 with hN
  have h2N : 2 * N = (d + 1) * d := two_mul_choose_succ_two d
  have hdN : 4 * d ≤ N + 6 := by nlinarith [Nat.mul_le_mul hd hd]
  have hdN' : d + 1 ≤ N := by nlinarith [Nat.mul_le_mul hd hd]
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 3 := ⟨q - 3, by omega⟩
  have hQpos : 1 ≤ (r + 3) ^ N := Nat.one_le_pow _ _ (by omega)
  obtain ⟨Q₀, hQ₀⟩ : ∃ Q₀, (r + 3) ^ N = Q₀ + 1 := ⟨(r + 3) ^ N - 1, by omega⟩
  have hsplit : (r + 3) ^ N = (r + 3) ^ (N - d) * (r + 3) ^ d := by
    rw [← pow_add]
    congr 1
    omega
  -- the two sums
  have hA := sum_irr_le (q := r + 3) (d := d) (by omega) (by omega) ((r + 3) ^ N)
    ((r + 3) ^ ((N + 1) / 2))
  have hB := two_mul_sum_subfield_le (q := r + 3) (d := d) (by omega) hd ((r + 3) ^ N)
  rw [← hN] at hA hB
  -- the auxiliary estimates
  have hP : 4 ≤ (r + 3) ^ d := by
    calc 4 ≤ 3 ^ 5 := by norm_num
      _ ≤ 3 ^ d := Nat.pow_le_pow_right (by norm_num) hd
      _ ≤ (r + 3) ^ d := Nat.pow_le_pow_left (by omega) d
  have hu : r + 3 ≤ (r + 3) ^ (N - d) := Nat.le_self_pow (by omega) _
  have hcs : (d - 2) * (d - 3) * (r + 3) ^ ((N + 1) / 2) ≤ (r + 3) ^ (N - d) := by
    have hexp : d - 3 + (N + 1) / 2 ≤ N - d := by omega
    calc (d - 2) * (d - 3) * (r + 3) ^ ((N + 1) / 2)
        ≤ 3 ^ (d - 3) * (r + 3) ^ ((N + 1) / 2) :=
          Nat.mul_le_mul_right _ (sub_mul_sub_le_three_pow hd)
      _ ≤ (r + 3) ^ (d - 3) * (r + 3) ^ ((N + 1) / 2) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
      _ = (r + 3) ^ (d - 3 + (N + 1) / 2) := (pow_add _ _ _).symm
      _ ≤ (r + 3) ^ (N - d) := Nat.pow_le_pow_right (by omega) hexp
  have hD : (r + 2) * d ^ 3 + 10 ≤ 2 * (r + 1) * (r + 3) ^ d := by
    have h3 : d ^ 3 + 5 ≤ (r + 3) ^ d :=
      (cube_add_five_le_three_pow hd).trans (Nat.pow_le_pow_left (by omega) d)
    nlinarith [Nat.mul_le_mul_left (2 * (r + 1)) h3]
  have key := count_ineq_aux (r := r) (Q₀ := Q₀) (u := (r + 3) ^ (N - d))
    (c := (d - 2) * (d - 3)) (s := (r + 3) ^ ((N + 1) / 2)) (D := d ^ 3) (P := (r + 3) ^ d)
    (A := ∑ m ∈ Finset.Icc 1 (d - 1), ((r + 3) ^ (m + 2).choose 2 - 1) *
      ((r + 3) ^ N + 1 + (m - 1) * (m - 2) * (r + 3) ^ ((N + 1) / 2)))
    (B := ∑ g ∈ N.divisors.filter (2 ≤ ·), ∑ e ∈ Finset.Icc 1 (d / g),
      (∑ i ∈ Finset.range ((e + 2).choose 2), ((r + 3) ^ g) ^ i) * (e * ((r + 3) ^ N) ^ 2))
    (by rw [← hQ₀]; exact hsplit) hP hu hcs (by rw [← hQ₀]; exact hA) (by rw [← hQ₀]; exact hB) hD
  rw [← hQ₀] at key
  have e1 : r + 3 - 1 = r + 2 := by omega
  have e2 : (r + 3) ^ N - 1 = Q₀ := by omega
  rw [e1, e2]
  linarith [key]

end MaximalLinearCombinations
