module

public import MaximalLinearCombinations.Weil.Smooth.CoverLowerBound
public import MaximalLinearCombinations.Weil.Smooth.DivisorAction
public import MaximalLinearCombinations.Weil.Smooth.RiemannRochIndex

/-!
# The Bombieri upper bound for twisted weights

Remove a degree-one place from the set of twisted places and apply the twisted
Bombieri bound. Its allowance of one also covers the removed place if it was
in the set. This gives a uniform upper bound for every twist fixing a
transcendental element, at all sufficiently large even exponents.
-/

public section

namespace MaximalLinearCombinations.Weil

variable {F L : Type*} [Field F] [Fintype F] [Field L] [Algebra F L]

/-- The total degree of the twisted places satisfies the twisted Bombieri bound. -/
theorem twistedWeight_le_bombieri (hL : IsFunctionField F L) {p e r : ℕ}
    [Fact p.Prime] [CharP F p] (hQ : Fintype.card F ^ r = p ^ (2 * e)) (γ : ℕ)
    (hR : RiemannBound F L γ) (hlarge : γ ^ 2 + 3 * γ + 1 < p ^ e)
    {P₀ : Place F L} (hP₀ : P₀.deg = 1) (σ : L ≃ₐ[F] L)
    (hfinite : (twistedPlaces σ r).Finite) :
    twistedWeight σ r ≤ Fintype.card F ^ r + (2 * γ + 1) * p ^ e := by
  classical
  have h := twisted_bombieri_bound_algEquiv hL hQ γ hR hlarge hP₀ σ
    (hfinite.toFinset.erase P₀) (fun P hP => by
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hP
      have htwist := mem_twistedPlaces.mp (hfinite.mem_toFinset.mp hmem)
      exact ⟨hne, fun w hw => by simpa only [Valuation.map_sub_swap] using htwist w hw⟩)
  rw [twistedWeight_eq_sum hfinite]
  by_cases hmem : P₀ ∈ hfinite.toFinset
  · rw [← Finset.sum_erase_add _ _ hmem, hP₀]
    exact h
  · rw [Finset.erase_eq_of_notMem hmem] at h
    omega

/-- The real-valued estimate used in the lower-bound combination. -/
theorem twistedWeight_real_le_bombieri (hL : IsFunctionField F L) {p e r : ℕ}
    [Fact p.Prime] [CharP F p] (hQ : Fintype.card F ^ r = p ^ (2 * e)) (γ : ℕ)
    (hR : RiemannBound F L γ) (hlarge : γ ^ 2 + 3 * γ + 1 < p ^ e)
    {P₀ : Place F L} (hP₀ : P₀.deg = 1) (σ : L ≃ₐ[F] L)
    (hfinite : (twistedPlaces σ r).Finite) :
    (twistedWeight σ r : ℝ) ≤
      (Fintype.card F : ℝ) ^ r + 1 + (2 * γ + 1) * Real.sqrt (Fintype.card F) ^ r := by
  have hcard : (Fintype.card F : ℝ) ^ r = (p : ℝ) ^ (2 * e) := by exact_mod_cast hQ
  have hsqrt : Real.sqrt (Fintype.card F) ^ r = (p : ℝ) ^ e := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    calc
      (Real.sqrt (Fintype.card F) ^ r) ^ 2 = (Real.sqrt (Fintype.card F) ^ 2) ^ r := by
        rw [← pow_mul, ← pow_mul, mul_comm r 2]
      _ = (Fintype.card F : ℝ) ^ r := by rw [Real.sq_sqrt (by positivity)]
      _ = ((p : ℝ) ^ e) ^ 2 := by rw [← pow_mul, mul_comm e 2, hcard]
  rw [hsqrt]
  have h := twistedWeight_le_bombieri hL hQ γ hR hlarge hP₀ σ hfinite
  exact_mod_cast (show twistedWeight σ r ≤ Fintype.card F ^ r + 1 + (2 * γ + 1) * p ^ e by
    omega)

/-- The estimate holds uniformly for all automorphisms fixing a transcendental
coordinate and all sufficiently large even exponents. -/
theorem eventually_twistedWeight_two_mul_le (hL : IsFunctionField F L) (γ : ℕ)
    (hR : RiemannBound F L γ) {P₀ : Place F L} (hP₀ : P₀.deg = 1)
    {y : L} (hy : Transcendental F y) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ σ : L ≃ₐ[F] L, σ y = y →
      (twistedWeight σ (2 * n) : ℝ) ≤
        (Fintype.card F : ℝ) ^ (2 * n) + 1 +
          (2 * γ + 1) * Real.sqrt (Fintype.card F) ^ (2 * n) := by
  obtain ⟨p, hchar⟩ := CharP.exists F
  obtain ⟨a, hp, hcard⟩ := FiniteField.card F p
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨γ ^ 2 + 3 * γ + 1 + 1, fun n hn σ hσ => ?_⟩
  have hQ : Fintype.card F ^ (2 * n) = p ^ (2 * (a * n)) := by
    rw [hcard, ← pow_mul]
    congr 1
    ring
  have hlarge : γ ^ 2 + 3 * γ + 1 < p ^ (a * n) := by
    calc γ ^ 2 + 3 * γ + 1 < n := by omega
      _ < p ^ n := Nat.lt_pow_self hp.one_lt
      _ ≤ p ^ (a * n) := Nat.pow_le_pow_right hp.pos (Nat.le_mul_of_pos_left n a.pos)
  exact twistedWeight_real_le_bombieri hL hQ γ hR hlarge hP₀ σ
    (finite_twistedPlaces hL hy σ hσ (by omega))

end MaximalLinearCombinations.Weil
