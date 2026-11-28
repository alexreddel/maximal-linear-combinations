module

public import MaximalLinearCombinations.Cubic.Algebra
public import MaximalLinearCombinations.Frobenius
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# The roots of the cubic `U³ + τ U + 1`

Let `k` be a finite field and `τ` an element of `k` such that `h(U) = U³ + τ U + 1` has no root
in `k`.  Over an algebraically closed algebraic extension `K`, a root `θ₀` of `h` and its
Frobenius conjugates `θ₁`, `θ₂` are the three distinct roots of `h`, and Frobenius permutes them
cyclically.  From them we get the constants `ρᵢ = (1 - θᵢ)⁻¹` of the cubic family, and check the
hypotheses `CubicParams` of the algebraic core.
-/

@[expose] public section

namespace MaximalLinearCombinations

variable (k : Type*) [Field k] [Finite k] (K : Type*) [Field K] [Algebra k K]
  [Algebra.IsAlgebraic k K]

/-- The three roots of `U³ + τ U + 1`, cyclically permuted by Frobenius. -/
structure CubicRoots (τ : k) (θ₀ θ₁ θ₂ : K) : Prop where
  σ₀ : frob k K θ₀ = θ₁
  σ₁ : frob k K θ₁ = θ₂
  σ₂ : frob k K θ₂ = θ₀
  ne₀₁ : θ₀ ≠ θ₁
  ne₁₂ : θ₁ ≠ θ₂
  ne₀₂ : θ₀ ≠ θ₂
  root : θ₀ ^ 3 + algebraMap k K τ * θ₀ + 1 = 0
  prod : (1 - θ₀) * (1 - θ₁) * (1 - θ₂) = 2 + algebraMap k K τ

variable {k K}

/-- If `U³ + τ U + 1` has no root in `k`, it has no root in `K` fixed by Frobenius. -/
theorem cubic_ne_zero_of_frob_fixed {τ : k} (hroot : ∀ u : k, u ^ 3 + τ * u + 1 ≠ 0) {x : K}
    (hx : frob k K x = x) : x ^ 3 + algebraMap k K τ * x + 1 ≠ 0 := by
  obtain ⟨u, rfl⟩ := (frob_apply_eq_self_iff k).mp hx
  intro h
  refine hroot u ((algebraMap k K).injective ?_)
  rw [map_zero, ← h]
  simp only [map_add, map_mul, map_pow, map_one]

/-- If `U³ + τ U + 1` has no root in `k`, then its three roots in `K` are distinct and cyclically
permuted by Frobenius. -/
theorem exists_cubicRoots [IsAlgClosed K] {τ : k} (hroot : ∀ u : k, u ^ 3 + τ * u + 1 ≠ 0) :
    ∃ θ₀ θ₁ θ₂ : K, CubicRoots k K τ θ₀ θ₁ θ₂ := by
  have hk := fun {x : K} => cubic_ne_zero_of_frob_fixed (K := K) hroot (x := x)
  set t := algebraMap k K τ
  have hσt : frob k K t = t := (frob k K).commutes τ
  obtain ⟨θ₀, hθ₀⟩ : ∃ θ₀ : K, θ₀ ^ 3 + t * θ₀ + 1 = 0 := by
    have hdeg : (Polynomial.X ^ 3 + Polynomial.C t * Polynomial.X + 1 : Polynomial K).natDegree
        = 3 := by compute_degree!
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_root _
      (Polynomial.degree_ne_of_natDegree_ne (hdeg ▸ (by norm_num : (3 : ℕ) ≠ 0)))
    exact ⟨x, by simpa using hx⟩
  have conj : ∀ x : K, x ^ 3 + t * x + 1 = 0 →
      (frob k K x) ^ 3 + t * frob k K x + 1 = 0 := by
    intro x hx
    have h := congrArg (frob k K) hx
    simpa only [map_add, map_mul, map_pow, map_one, map_zero, hσt] using h
  set θ₁ := frob k K θ₀ with hθ₁def
  set θ₂ := frob k K θ₁ with hθ₂def
  have hθ₁ : θ₁ ^ 3 + t * θ₁ + 1 = 0 := conj θ₀ hθ₀
  have hθ₂ : θ₂ ^ 3 + t * θ₂ + 1 = 0 := conj θ₁ hθ₁
  have ne01 : θ₀ ≠ θ₁ := fun h => hk h.symm hθ₀
  have ne12 : θ₁ ≠ θ₂ := fun h => ne01 ((frob k K).injective h)
  have hS : θ₀ ^ 2 + θ₀ * θ₁ + θ₁ ^ 2 + t = 0 := by
    have h : (θ₀ - θ₁) * (θ₀ ^ 2 + θ₀ * θ₁ + θ₁ ^ 2 + t) = 0 := by
      linear_combination hθ₀ - hθ₁
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr ne01)
  have hP : θ₀ * θ₁ * (θ₀ + θ₁) = 1 := by linear_combination θ₀ * hS - hθ₀
  have fact : ∀ U : K, U ^ 3 + t * U + 1 = (U - θ₀) * (U - θ₁) * (U + θ₀ + θ₁) := by
    intro U
    linear_combination U * hS - hP
  have ne20 : θ₂ ≠ θ₀ := by
    intro h
    have hfix : frob k K (-θ₀ - θ₁) = -θ₀ - θ₁ := by
      rw [map_sub, map_neg, ← hθ₁def, ← hθ₂def, h]
      ring
    refine hk hfix ?_
    rw [fact]
    ring
  have hsum : θ₂ = -θ₀ - θ₁ := by
    have h := hθ₂
    rw [fact] at h
    rcases mul_eq_zero.mp h with h' | h'
    · rcases mul_eq_zero.mp h' with h'' | h''
      · exact absurd (sub_eq_zero.mp h'') ne20
      · exact absurd (sub_eq_zero.mp h'').symm ne12
    · linear_combination h'
  refine ⟨θ₀, θ₁, θ₂, rfl, rfl, ?_, ne01, ne12, ne20.symm, hθ₀, ?_⟩
  · rw [hsum, map_sub, map_neg, ← hθ₁def, ← hθ₂def, hsum]
    ring
  · have h := fact 1
    rw [hsum]
    linear_combination -h

/-- The parameters built from the roots satisfy the hypotheses of the algebraic core. -/
theorem CubicRoots.params {τ : k} {θ₀ θ₁ θ₂ : K} (R : CubicRoots k K τ θ₀ θ₁ θ₂) (hτ : τ ≠ -3)
    (hroot : ∀ u : k, u ^ 3 + τ * u + 1 ≠ 0) (a : k) {b : K}
    (hb : frob k K (frob k K (frob k K b)) = b) (hab : a ≠ 0 ∨ b ≠ 0) :
    CubicParams (frob k K : K →+* K) (algebraMap k K a) (1 - θ₀)⁻¹ (1 - θ₁)⁻¹ (1 - θ₂)⁻¹ b
      (frob k K b) (frob k K (frob k K b)) := by
  set t := algebraMap k K τ with ht
  have h2t : 2 + t ≠ 0 := by
    have h := cubic_ne_zero_of_frob_fixed (K := K) hroot (x := 1) (map_one _)
    intro h0
    exact h (by linear_combination h0)
  have hprod := R.prod
  have hne : (1 - θ₀) * (1 - θ₁) * (1 - θ₂) ≠ 0 := hprod ▸ h2t
  have h₀ : 1 - θ₀ ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hne)
  have h₁ : 1 - θ₁ ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hne)
  have h₂ : 1 - θ₂ ≠ 0 := right_ne_zero_of_mul hne
  have hc : (1 - θ₀)⁻¹ * (1 - θ₁)⁻¹ * (1 - θ₂)⁻¹ = (2 + t)⁻¹ := by
    rw [← mul_inv, ← mul_inv, hprod]
  have hct : (2 + t)⁻¹ * (2 + t) = 1 := inv_mul_cancel₀ h2t
  refine
    { σa := (frob k K).commutes a
      σr₀ := ?_
      σr₁ := ?_
      σr₂ := ?_
      σb₀ := rfl
      σb₁ := rfl
      σb₂ := hb
      r₀_ne := inv_ne_zero h₀
      hc := ?_
      hroot := ?_
      hab := hab.imp (fun h => (map_ne_zero (algebraMap k K)).mpr h) id
      hs := ⟨θ₀, ?_, fun h => h₀ (by rw [h, sub_self])⟩ }
  · change frob k K (1 - θ₀)⁻¹ = _
    rw [map_inv₀, map_sub, map_one, R.σ₀]
  · change frob k K (1 - θ₁)⁻¹ = _
    rw [map_inv₀, map_sub, map_one, R.σ₁]
  · change frob k K (1 - θ₂)⁻¹ = _
    rw [map_inv₀, map_sub, map_one, R.σ₂]
  · rw [hc]
    intro h
    apply hτ
    apply (algebraMap k K).injective
    have h3 : 2 + t = -1 := by
      have := congrArg (· * (2 + t)) h
      simp only [hct] at this
      linear_combination this
    rw [map_neg, ← ht]
    simp only [map_ofNat]
    linear_combination h3
  · intro α hα
    change frob k K α = α at hα
    rw [hc]
    have h := cubic_ne_zero_of_frob_fixed (K := K) hroot (x := α + 1) (by rw [map_add, hα, map_one])
    intro h0
    apply h
    have : (2 + t)⁻¹ * ((α + 1) ^ 3 + t * (α + 1) + 1) = 0 := by
      linear_combination h0 + (α + 1) * hct
    exact (mul_eq_zero.mp this).resolve_left (inv_ne_zero h2t)
  · rintro rfl
    have := R.root
    simp at this

end MaximalLinearCombinations
