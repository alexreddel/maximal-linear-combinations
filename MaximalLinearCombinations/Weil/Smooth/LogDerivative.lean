module

public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
public import Mathlib.Tactic.LinearCombination

/-!
# Logarithmic derivatives of products of linear factors

The Euler operator `θ = X d/dX` acts on power series by `θ (∑ aₙ Xⁿ) = ∑ n aₙ Xⁿ`, and it is a
derivation.  We say that `G` is the *logarithmic derivative* of `F` when `θ F = F G`, that is,
`G = X F'/F`.

For a linear factor `1 - a X` the logarithmic derivative is `-∑_{k ≥ 1} aᵏ Xᵏ`.  Hence, over an
integral domain, if `Z · ∏ⱼ (1 - βⱼ X) = ∏ᵢ (1 - αᵢ X)` and `θ Z = Z G`, then for every `k ≥ 1`

  `coeff k G = ∑ⱼ βⱼ ᵏ - ∑ᵢ αᵢ ᵏ`.

Applied to the zeta function of a function field over `𝔽_q`, with `Z(t) (1 - t) (1 - q t) = L(t)`
and `L(t) = ∏ᵢ (1 - αᵢ t)`, this gives the number `N_k` of places of degree one over `𝔽_{q^k}`:
`N_k = q ^ k + 1 - ∑ᵢ αᵢ ᵏ` (Stichtenoth, *Algebraic Function Fields and Codes*, Corollary 5.1.16).
-/

@[expose] public section

open PowerSeries

namespace MaximalLinearCombinations.Weil

variable {R : Type*} [CommRing R]

/-- The Euler operator `θ = X d/dX` on power series. -/
noncomputable def eulerOp (f : R⟦X⟧) : R⟦X⟧ := X * d⁄dX f

theorem coeff_eulerOp (f : R⟦X⟧) (n : ℕ) : coeff n (eulerOp f) = n * coeff n f := by
  rcases n with _ | n
  · simp [eulerOp]
  · rw [eulerOp, coeff_succ_X_mul, coeff_derivative]
    push_cast
    ring

theorem eulerOp_mul (f g : R⟦X⟧) : eulerOp (f * g) = eulerOp f * g + f * eulerOp g := by
  simp only [eulerOp, Derivation.leibniz, smul_eq_mul]
  ring

/-- If `θ f = f F` and `θ g = g G` then `θ (f g) = f g (F + G)`. -/
theorem eulerOp_mul_of_eq {f g F G : R⟦X⟧} (hf : eulerOp f = f * F) (hg : eulerOp g = g * G) :
    eulerOp (f * g) = f * g * (F + G) := by
  rw [eulerOp_mul, hf, hg]
  ring

/-- The series `∑_{k ≥ 1} aᵏ Xᵏ`. -/
noncomputable def powTail (a : R) : R⟦X⟧ :=
  mk fun k => if k = 0 then 0 else a ^ k

theorem coeff_powTail (a : R) (k : ℕ) : coeff k (powTail a) = if k = 0 then 0 else a ^ k := by
  simp [powTail]

theorem one_sub_mul_powTail (a : R) : (1 - C a * X) * powTail a = C a * X := by
  ext k
  rcases k with _ | k
  · simp [powTail]
  · rw [sub_mul, one_mul, map_sub, mul_assoc, coeff_C_mul, coeff_succ_X_mul, coeff_C_mul]
    rcases k with _ | k
    · simp [powTail]
    · simp [powTail, pow_succ, coeff_X]
      ring

/-- The logarithmic derivative of `1 - a X` is `-∑_{k ≥ 1} aᵏ Xᵏ`. -/
theorem eulerOp_one_sub (a : R) : eulerOp (1 - C a * X) = (1 - C a * X) * -powTail a := by
  rw [mul_neg, one_sub_mul_powTail]
  simp [eulerOp, map_sub, Derivation.leibniz, mul_comm]

/-- The logarithmic derivative of `∏ᵢ (1 - αᵢ X)` is `-∑ᵢ ∑_{k ≥ 1} αᵢ ᵏ Xᵏ`. -/
theorem eulerOp_prod_one_sub {ι : Type*} (s : Finset ι) (α : ι → R) :
    eulerOp (∏ i ∈ s, (1 - C (α i) * X)) = (∏ i ∈ s, (1 - C (α i) * X)) *
      -∑ i ∈ s, powTail (α i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [eulerOp]
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, eulerOp_mul_of_eq (eulerOp_one_sub _) ih]
    ring

theorem constantCoeff_prod_one_sub {ι : Type*} (s : Finset ι) (α : ι → R) :
    constantCoeff (∏ i ∈ s, (1 - C (α i) * X)) = 1 := by
  simp [map_prod]

/-- **Coefficients of a logarithmic derivative.**  Over an integral domain, if
`Z · ∏ⱼ (1 - βⱼ X) = ∏ᵢ (1 - αᵢ X)` and `θ Z = Z G`, then the `k`-th coefficient of `G` is
`∑ⱼ βⱼ ᵏ - ∑ᵢ αᵢ ᵏ` for every `k ≥ 1`. -/
theorem coeff_logDeriv_of_mul_prod_eq_prod [IsDomain R] {ι κ : Type*} (s : Finset ι)
    (α : ι → R) (t : Finset κ) (β : κ → R) {Z G : R⟦X⟧} (hZ : eulerOp Z = Z * G)
    (h : Z * ∏ j ∈ t, (1 - C (β j) * X) = ∏ i ∈ s, (1 - C (α i) * X)) {k : ℕ} (hk : k ≠ 0) :
    coeff k G = ∑ j ∈ t, β j ^ k - ∑ i ∈ s, α i ^ k := by
  have h1 := eulerOp_mul_of_eq hZ (eulerOp_prod_one_sub t β)
  rw [h, eulerOp_prod_one_sub] at h1
  have hP : (∏ i ∈ s, (1 - C (α i) * X)) ≠ 0 := by
    intro h0
    simpa [h0] using constantCoeff_prod_one_sub s α
  have hG := mul_left_cancel₀ hP h1
  have hc := congrArg (coeff k) hG
  simp only [map_neg, map_add, map_sum, coeff_powTail, hk, ite_false] at hc
  linear_combination -hc

end MaximalLinearCombinations.Weil
