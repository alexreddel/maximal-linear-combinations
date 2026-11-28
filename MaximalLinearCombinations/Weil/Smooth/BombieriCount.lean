module

public import MaximalLinearCombinations.Weil.Smooth.RationalPlace
public import MaximalLinearCombinations.Weil.Smooth.RiemannRochSpace
public import MaximalLinearCombinations.Weil.Smooth.Approximation
public import MaximalLinearCombinations.Weil.Smooth.VanishingBound
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.CharP.Algebra

/-!
# Ingredients of Bombieri's argument

Bombieri's auxiliary function has the shape `f = ∑ xᵢ ^ q₀ yᵢ ^ Q` with `xᵢ ∈ L(m P₀)`,
`yᵢ ∈ L(n P₀)` for a place `P₀` of degree one, subject to the relation `∑ xᵢ ^ q₀ yᵢ = 0`.
This file collects two inputs to the argument that do not involve the Frobenius congruence.

* `sum_pow_mul_pow_mem_riemannRochSpace` (poles): if `xᵢ ∈ L(A)` and `yᵢ ∈ L(B)`, then
  `∑ xᵢ ^ a yᵢ ^ b ∈ L(a A + b B)`.
* `bombieri_ell_lt` (dimension count): Riemann's inequality with parameter `γ` gives
  `ℓ((m q₀ + n) P₀) < ℓ(m P₀) ℓ(n P₀)` for `m = q₀ - 1`, `n = q₀ + 2 γ`, as soon as
  `γ² + 3γ + 1 < q₀`.  This makes a nontrivial relation `∑ xᵢ ^ q₀ yᵢ = 0` exist.
-/

@[expose] public section

namespace MaximalLinearCombinations.Weil

variable {E K : Type*} [Field E] [Field K] [Algebra E K]

/-- **Poles of the auxiliary function.** If `xᵢ ∈ L(A)` and `yᵢ ∈ L(B)`, then
`∑ xᵢ ^ a yᵢ ^ b ∈ L(a A + b B)`. -/
theorem sum_pow_mul_pow_mem_riemannRochSpace {ι : Type*} (s : Finset ι) (x y : ι → K)
    {A B : Divisor E K} (a b : ℕ) (hx : ∀ i ∈ s, x i ∈ riemannRochSpace A)
    (hy : ∀ i ∈ s, y i ∈ riemannRochSpace B) :
    ∑ i ∈ s, x i ^ a * y i ^ b ∈ riemannRochSpace (a • A + b • B) := by
  refine Submodule.sum_mem _ fun i hi => ?_
  have hxi := mem_riemannRochSpace.mp (hx i hi)
  have hyi := mem_riemannRochSpace.mp (hy i hi)
  refine mem_riemannRochSpace.mpr fun P => ?_
  rw [map_mul, map_pow, map_pow, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply,
    WithZero.exp_add, WithZero.exp_nsmul, WithZero.exp_nsmul]
  exact mul_le_mul' (pow_le_pow_left₀ zero_le (hxi P) a) (pow_le_pow_left₀ zero_le (hyi P) b)

/-- Elements of `L(k P₀)` are regular away from `P₀`. -/
theorem v_le_one_of_mem_riemannRochSpace_single {P₀ P : Place E K} (hP : P ≠ P₀) {k : ℤ}
    {x : K} (hx : x ∈ riemannRochSpace (Finsupp.single P₀ k)) : P.v x ≤ 1 := by
  have h := mem_riemannRochSpace.mp hx P
  rwa [Finsupp.single_eq_of_ne hP, WithZero.exp_zero] at h

/-- **Bombieri's dimension count.** If Riemann's inequality holds with parameter `γ` and
`γ² + 3γ + 1 < q₀`, then with `m = q₀ - 1` and `n = q₀ + 2γ`,
`ℓ((m q₀ + n) P₀) < ℓ(m P₀) ℓ(n P₀)` at any place `P₀` of degree one. -/
theorem bombieri_ell_lt (hK : IsFunctionField E K) {γ : ℕ}
    (hR : ∀ D : Divisor E K, divisorDeg D + 1 - (γ : ℤ) ≤ (ell D : ℤ)) {P₀ : Place E K}
    (hP₀ : P₀.deg = 1) {q₀ : ℕ} (hlarge : γ ^ 2 + 3 * γ + 1 < q₀) :
    ell (Finsupp.single P₀ (((q₀ - 1) * q₀ + (q₀ + 2 * γ) : ℕ) : ℤ)) <
      ell (Finsupp.single P₀ ((q₀ - 1 : ℕ) : ℤ)) *
        ell (Finsupp.single P₀ ((q₀ + 2 * γ : ℕ) : ℤ)) := by
  have hq₀ : 1 ≤ q₀ := by omega
  have hsingle : ∀ k : ℕ, divisorDeg (Finsupp.single P₀ (k : ℤ)) = k := fun k => by
    rw [divisorDeg_single, hP₀, Nat.cast_one, mul_one]
  have hnonneg : ∀ k : ℕ, 0 ≤ Finsupp.single P₀ (k : ℤ) := fun k =>
    Finsupp.single_nonneg.mpr (by positivity)
  have h1 := ell_le_of_nonneg hK (hnonneg ((q₀ - 1) * q₀ + (q₀ + 2 * γ)))
  have h2 := hR (Finsupp.single P₀ ((q₀ - 1 : ℕ) : ℤ))
  have h3 := hR (Finsupp.single P₀ ((q₀ + 2 * γ : ℕ) : ℤ))
  rw [hsingle] at h1 h2 h3
  set a : ℤ := (ell (Finsupp.single P₀ ((q₀ - 1 : ℕ) : ℤ)) : ℤ)
  set b : ℤ := (ell (Finsupp.single P₀ ((q₀ + 2 * γ : ℕ) : ℤ)) : ℤ)
  set c : ℤ := (ell (Finsupp.single P₀ (((q₀ - 1) * q₀ + (q₀ + 2 * γ) : ℕ) : ℤ)) : ℤ)
  push_cast [Nat.cast_sub hq₀] at h1 h2 h3
  have hl : (γ : ℤ) ^ 2 + 3 * γ + 1 < q₀ := by exact_mod_cast hlarge
  have ha : (q₀ : ℤ) - γ ≤ a := by linarith
  have hb : (q₀ : ℤ) + γ + 1 ≤ b := by linarith
  have hγ : (0 : ℤ) ≤ γ := by positivity
  have hpos : (0 : ℤ) ≤ q₀ - γ := by nlinarith
  have hab : ((q₀ : ℤ) - γ) * (q₀ + γ + 1) ≤ a * b :=
    mul_le_mul ha hb (by linarith) (by linarith)
  have key : ((q₀ : ℤ) - 1) * q₀ + (q₀ + 2 * γ) + 1 < ((q₀ : ℤ) - γ) * (q₀ + γ + 1) := by
    ring_nf
    linarith
  have hc : c < a * b := by linarith
  rw [← Nat.cast_lt (α := ℤ), Nat.cast_mul]
  exact hc

end MaximalLinearCombinations.Weil
