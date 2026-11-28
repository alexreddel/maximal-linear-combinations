module

public import MaximalLinearCombinations.Weil.Singular.DivisorComparison

/-!
# Translating a Riemann–Roch space by a function

Multiplication by a nonzero function identifies the two spaces whose divisors
differ by its valuation exponents. When the principal divisor has degree zero,
this gives a way to transfer the Riemann inequality.
-/

@[expose] public section

namespace MaximalLinearCombinations.Weil

variable {E K : Type*} [Field E] [Field K] [Algebra E K]

private noncomputable def multiplyInRiemannRochSpace (D A : Divisor E K) {t : K}
    (ht : ∀ P, P.v t = WithZero.exp (A P)) :
    riemannRochSpace D →ₗ[E] riemannRochSpace (D + A) :=
  ((LinearMap.mul E K t).domRestrict _).codRestrict _ fun x =>
    mem_riemannRochSpace.mpr fun P => by
      change P.v (t * (x : K)) ≤ WithZero.exp ((D + A : Divisor E K) P)
      rw [map_mul, ht, Finsupp.add_apply, WithZero.exp_add, mul_comm]
      exact mul_le_mul_of_nonneg_right (mem_riemannRochSpace.mp x.2 P) zero_le

/-- If `v_P(t) = exp (A P)` for every place, multiplication by `t` is an isomorphism
`L(D) ≃ L(D + A)`. -/
private noncomputable def riemannRochSpaceEquivOfValuation (D A : Divisor E K) {t : K} (ht0 : t ≠ 0)
    (ht : ∀ P, P.v t = WithZero.exp (A P)) :
    riemannRochSpace D ≃ₗ[E] riemannRochSpace (D + A) := by
  let f := multiplyInRiemannRochSpace D A ht
  refine LinearEquiv.ofBijective f ⟨?_, ?_⟩
  · intro x y h
    apply Subtype.ext
    exact mul_left_cancel₀ ht0 (congrArg Subtype.val h)
  · intro y
    have hti : ∀ P : Place E K, P.v t⁻¹ = WithZero.exp ((-A : Divisor E K) P) := by
      intro P
      rw [map_inv₀, ht, Finsupp.neg_apply, WithZero.exp_neg]
    let g := multiplyInRiemannRochSpace (D + A) (-A) hti
    have hg : ((g y : K)) ∈ riemannRochSpace D := by
      have he : riemannRochSpace (D + A + -A) = riemannRochSpace D :=
        congrArg riemannRochSpace (add_neg_cancel_right D A)
      exact he.le (g y).2
    refine ⟨⟨g y, hg⟩, Subtype.ext ?_⟩
    change t * (t⁻¹ * (y : K)) = y
    rw [← mul_assoc, mul_inv_cancel₀ ht0, one_mul]

/-- A degree-zero principal shift leaves the Riemann inequality invariant. -/
theorem riemannInequality_of_principal_shift {D A : Divisor E K} {t : K} {γ : ℕ}
    (ht0 : t ≠ 0) (ht : ∀ P, P.v t = WithZero.exp (A P)) (hdeg : divisorDeg A = 0)
    (h : divisorDeg (D + A) + 1 - (γ : ℤ) ≤ (ell (D + A) : ℤ)) :
    divisorDeg D + 1 - (γ : ℤ) ≤ (ell D : ℤ) := by
  have he : ell D = ell (D + A) := (riemannRochSpaceEquivOfValuation D A ht0 ht).finrank_eq
  simpa [divisorDeg_add, hdeg, ← he] using h

end MaximalLinearCombinations.Weil
