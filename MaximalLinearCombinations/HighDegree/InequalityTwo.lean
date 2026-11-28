module

public import MaximalLinearCombinations.HighDegree.Bounds
public import MaximalLinearCombinations.HighDegree.Existence

/-!
# The counting inequality over the field with two elements

Over the field with two elements the trivial count of forbidden curves is tight: there are
`2 ^ N - 1` forms of degree `d - 1` and each has about `2 ^ N` points, out of `2 ^ (2 N)`.
The necessary margin comes from discarding the forms divisible by one of the seven lines.
`irrBoundTwo d m` is the resulting bound for the number of geometrically irreducible forms of
degree `m`, which for `m = d - 1` is

`2 ^ N - 1 - 7 (2 ^ (N - d) - 1) + 21 (2 ^ (N - 2 d + 1) - 1)`.

With this bound the counting inequality holds for every `d ≥ 5`:

* for `5 ≤ d ≤ 15` it is checked by direct computation (`countIneq_two_small`);
* for `d ≥ 16` it follows from the estimates of `Bounds.lean` (`countIneq_two_large`).
-/

@[expose] public section

namespace MaximalLinearCombinations

/-- A bound for the number of geometrically irreducible forms of degree `m` over the field with
two elements, used in degree `d`. -/
def irrBoundTwo (d m : ℕ) : ℕ :=
  if m + 1 = d then 2 ^ (d + 1).choose 2 + 21 * 2 ^ (d - 1).choose 2 - 7 * 2 ^ d.choose 2 - 15
  else 2 ^ (m + 2).choose 2 - 1

set_option maxRecDepth 100000 in
/-- The counting inequality over the field with two elements for `5 ≤ d ≤ 15`, by direct
computation. -/
private theorem countIneq_two_small : ∀ d ∈ Finset.Icc 5 15, CountIneq 2 d (irrBoundTwo d) := by
  unfold CountIneq
  decide

/-- The abstract inequality behind `countIneq_two_large`. -/
private theorem count_ineq_aux_two {Q₀ u c s D P A B S : ℕ} (hP : 1 ≤ P) (hu : 1 ≤ u)
    (hS : S + 4 * u ≤ Q₀ + 1) (hcs : c * s ≤ u) (hA : A ≤ S * (Q₀ + 1 + 1 + c * s))
    (hB : 2 * B * P ≤ u * (Q₀ + 1) ^ 2 * D) (hD : D ≤ 2 * P) :
    Q₀ * A + B < Q₀ * (Q₀ + 1) ^ 2 := by
  have hB' : B ≤ u * (Q₀ + 1) ^ 2 := by
    have h1 : 2 * B * P ≤ u * (Q₀ + 1) ^ 2 * (2 * P) := hB.trans (Nat.mul_le_mul_left _ hD)
    have h2 : (2 * P) * B ≤ (2 * P) * (u * (Q₀ + 1) ^ 2) := by nlinarith [h1]
    exact Nat.le_of_mul_le_mul_left h2 (by omega)
  have h0 : Q₀ * (Q₀ + 1 + 1 + u) ≤ (Q₀ + 1) ^ 2 + u * (Q₀ + 1) := by nlinarith [Nat.zero_le u]
  have h1 : Q₀ * A ≤ S * ((Q₀ + 1) ^ 2 + u * (Q₀ + 1)) := by
    calc Q₀ * A ≤ Q₀ * (S * (Q₀ + 1 + 1 + c * s)) := Nat.mul_le_mul_left _ hA
      _ ≤ Q₀ * (S * (Q₀ + 1 + 1 + u)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.add_le_add_left hcs _))
      _ = S * (Q₀ * (Q₀ + 1 + 1 + u)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h0
  have h2 := Nat.mul_le_mul_right ((Q₀ + 1) ^ 2 + u * (Q₀ + 1)) hS
  have h6 : (Q₀ + 1) ^ 2 ≤ u * (Q₀ + 1) ^ 2 := Nat.le_mul_of_pos_left _ hu
  have h7 : 1 ≤ (Q₀ + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  nlinarith [h1, h2, hB', h6, h7, Nat.zero_le (u * u * (Q₀ + 1))]

private theorem cube_le_two_pow {d : ℕ} (hd : 10 ≤ d) : d ^ 3 ≤ 2 ^ d := by
  induction d, hd using Nat.le_induction with
  | base => norm_num
  | succ d hd ih =>
    have h1 : 10 * d ^ 2 ≤ d ^ 3 := by
      calc 10 * d ^ 2 ≤ d * d ^ 2 := Nat.mul_le_mul_right _ hd
        _ = d ^ 3 := by ring
    have h2 : d ≤ d ^ 2 := by nlinarith
    have h3 : 2 ^ (d + 1) = 2 * 2 ^ d := pow_succ' 2 d
    rw [h3]
    nlinarith [ih, h1, h2]

/-- The counting inequality over the field with two elements for `d ≥ 16`. -/
private theorem countIneq_two_large {d : ℕ} (hd : 16 ≤ d) : CountIneq 2 d (irrBoundTwo d) := by
  rw [CountIneq]
  set N := (d + 1).choose 2 with hN
  have h2N : 2 * N = (d + 1) * d := two_mul_choose_succ_two d
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 2 := ⟨d - 2, by omega⟩
  have hNd : N = (n + 2).choose 2 + (n + 2) := choose_two_succ n
  have hd1 : (n + 2).choose 2 = (n + 1).choose 2 + (n + 1) := by
    rw [Nat.choose_succ_succ' (n + 1) 1, Nat.choose_one_right, add_comm]
  have hN4 : 4 * (n + 2) + 1 ≤ N := by nlinarith [Nat.mul_le_mul hd hd]
  set u := 2 ^ (n + 2).choose 2 with hu
  set u₃ := 2 ^ (n + 1).choose 2 with hu₃
  have hQu : 2 ^ N = u * 2 ^ (n + 2) := by rw [hu, ← pow_add, hNd]
  have huu₃ : u = u₃ * 2 ^ (n + 1) := by rw [hu, hu₃, ← pow_add, hd1]
  have hpow21 : 21 ≤ 2 ^ (n + 1) := by
    calc 21 ≤ 2 ^ 5 := by norm_num
      _ ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h21 : 21 * u₃ ≤ u := by
    rw [huu₃, mul_comm]
    exact Nat.mul_le_mul_left _ hpow21
  have hpow7 : 7 ≤ 2 ^ (n + 2) := by
    calc 7 ≤ 2 ^ 3 := by norm_num
      _ ≤ 2 ^ (n + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h7u : 7 * u ≤ 2 ^ N := by
    rw [hQu, mul_comm]
    exact Nat.mul_le_mul_left _ hpow7
  have hu1 : 1 ≤ u := Nat.one_le_pow _ _ (by norm_num)
  obtain ⟨Q₀, hQ₀⟩ : ∃ Q₀, 2 ^ N = Q₀ + 1 :=
    ⟨2 ^ N - 1, by have := Nat.one_le_pow N 2 (by norm_num); omega⟩
  -- the sum of the bounds for the numbers of irreducible forms
  have hS : (∑ m ∈ Finset.Icc 1 (n + 2 - 1), irrBoundTwo (n + 2) m) + 4 * u ≤ Q₀ + 1 := by
    rw [show n + 2 - 1 = n + 1 from rfl, Finset.sum_Icc_succ_top (by omega)]
    have hlow : ∑ m ∈ Finset.Icc 1 n, irrBoundTwo (n + 2) m ≤ 2 * u := by
      refine le_trans (Finset.sum_le_sum fun m hm => ?_) (sum_pow_choose_le (le_refl 2) n)
      have hm2 := (Finset.mem_Icc.mp hm).2
      have hne : ¬(m + 1 = n + 2) := by omega
      simp only [irrBoundTwo, hne, ↓reduceIte]
      exact Nat.sub_le _ _
    have htop : irrBoundTwo (n + 2) (n + 1) = 2 ^ N + 21 * u₃ - 7 * u - 15 := by
      simp [irrBoundTwo, N, u, u₃]
    rw [htop, ← hQ₀]
    omega
  -- the first sum
  have hA : ∑ m ∈ Finset.Icc 1 (n + 2 - 1), irrBoundTwo (n + 2) m *
      (2 ^ N + 1 + (m - 1) * (m - 2) * 2 ^ ((N + 1) / 2)) ≤
      (∑ m ∈ Finset.Icc 1 (n + 2 - 1), irrBoundTwo (n + 2) m) *
        (Q₀ + 1 + 1 + (n + 2 - 2) * (n + 2 - 3) * 2 ^ ((N + 1) / 2)) := by
    rw [Finset.sum_mul, ← hQ₀]
    refine Finset.sum_le_sum fun m hm => ?_
    have hm2 := (Finset.mem_Icc.mp hm).2
    refine Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ ?_) _)
    exact Nat.mul_le_mul (by omega) (by omega)
  -- the second sum
  have hB := two_mul_sum_subfield_le_of_exponent (q := 2) (d := n + 2)
    (X := N - 2 * (n + 2)) (le_refl 2)
    (fun g hg e he => exponent_le_sub_two_mul (by omega) hg he) (2 ^ N)
  rw [← hN] at hB
  have hB' : 2 * (∑ g ∈ N.divisors.filter (2 ≤ ·), ∑ e ∈ Finset.Icc 1 ((n + 2) / g),
      (∑ i ∈ Finset.range ((e + 2).choose 2), (2 ^ g) ^ i) * (e * (2 ^ N) ^ 2)) * 2 ^ (n + 2) ≤
      u * (Q₀ + 1) ^ 2 * (n + 2) ^ 3 := by
    have hsplit : 2 ^ (N - 2 * (n + 2)) * 2 ^ (n + 2) = u := by
      rw [hu, ← pow_add]
      congr 1
      omega
    calc _ ≤ 2 ^ (N - 2 * (n + 2)) * (2 ^ N) ^ 2 * (n + 2) ^ 3 * 2 ^ (n + 2) :=
          Nat.mul_le_mul_right _ hB
      _ = 2 ^ (N - 2 * (n + 2)) * 2 ^ (n + 2) * (2 ^ N) ^ 2 * (n + 2) ^ 3 := by ring
      _ = u * (Q₀ + 1) ^ 2 * (n + 2) ^ 3 := by rw [hsplit, hQ₀]
  have hD : (n + 2) ^ 3 ≤ 2 * 2 ^ (n + 2) :=
    (cube_le_two_pow (by omega)).trans (Nat.le_mul_of_pos_left _ (by norm_num))
  have hcs : (n + 2 - 2) * (n + 2 - 3) * 2 ^ ((N + 1) / 2) ≤ u := by
    have hc : (n + 2 - 2) * (n + 2 - 3) ≤ 2 ^ (n + 2) := by
      have h1 : (n + 2 - 2) * (n + 2 - 3) ≤ (n + 2) ^ 3 := by
        calc (n + 2 - 2) * (n + 2 - 3) ≤ (n + 2) * (n + 2) :=
              Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
          _ ≤ (n + 2) * (n + 2) * (n + 2) := Nat.le_mul_of_pos_right _ (by omega)
          _ = (n + 2) ^ 3 := by ring
      exact h1.trans (cube_le_two_pow (by omega))
    have hexp : n + 2 + (N + 1) / 2 ≤ (n + 2).choose 2 := by omega
    calc (n + 2 - 2) * (n + 2 - 3) * 2 ^ ((N + 1) / 2)
        ≤ 2 ^ (n + 2) * 2 ^ ((N + 1) / 2) := Nat.mul_le_mul_right _ hc
      _ = 2 ^ (n + 2 + (N + 1) / 2) := (pow_add _ _ _).symm
      _ ≤ u := Nat.pow_le_pow_right (by norm_num) hexp
  have key := count_ineq_aux_two (Nat.one_le_pow (n + 2) 2 (by norm_num)) hu1 hS hcs hA hB' hD
  have e2 : 2 ^ N - 1 = Q₀ := by omega
  rw [show (2 : ℕ) - 1 = 1 from rfl, one_mul, one_mul, e2, hQ₀]
  rw [hQ₀] at key
  exact key

/-- **The counting inequality over the field with two elements**, for every `d ≥ 5`. -/
theorem countIneq_two {d : ℕ} (hd : 5 ≤ d) : CountIneq 2 d (irrBoundTwo d) := by
  by_cases h : d ≤ 15
  · exact countIneq_two_small d (Finset.mem_Icc.mpr ⟨hd, h⟩)
  · exact countIneq_two_large (by omega)

end MaximalLinearCombinations
