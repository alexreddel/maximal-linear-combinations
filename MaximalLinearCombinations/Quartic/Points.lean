module

public import MaximalLinearCombinations.Quartic.Criterion

/-!
# The quartic criterion for points on two rational curves

We apply the quartic criterion to the points `P = (α, α³, 1)` and `Q = (β, β², 1)`, where `α`
has degree seven and `β` has degree three over the finite field `k`.

A monomial `x ^ a * y ^ b * z ^ c` takes the value `α ^ (a + 3 b)` at `P` and `β ^ (a + 2 b)`
at `Q`.  So the first two hypotheses of the criterion hold automatically, and the third becomes
the linear independence over `k` of the ten vectors `(α ^ (a + 3 b), β ^ (a + 2 b))`, one for
each cubic monomial.
-/

@[expose] public section

open MvPolynomial

namespace MaximalLinearCombinations

/-- Exponents of `x` in the ten cubic monomials. -/
def cubicA : Fin 10 → ℕ := ![3, 2, 2, 1, 1, 1, 0, 0, 0, 0]

/-- Exponents of `y` in the ten cubic monomials. -/
def cubicB : Fin 10 → ℕ := ![0, 1, 0, 2, 1, 0, 3, 2, 1, 0]

/-- Exponents of `z` in the ten cubic monomials. -/
def cubicC : Fin 10 → ℕ := ![0, 0, 1, 0, 1, 2, 0, 1, 2, 3]

/-- Exponents of `x` in the six quadratic monomials. -/
def conicA : Fin 6 → ℕ := ![2, 1, 1, 0, 0, 0]

/-- Exponents of `y` in the six quadratic monomials. -/
def conicB : Fin 6 → ℕ := ![0, 1, 0, 2, 1, 0]

/-- Exponents of `z` in the six quadratic monomials. -/
def conicC : Fin 6 → ℕ := ![0, 0, 1, 0, 1, 2]

variable {k : Type*} [Field k] [Finite k] {E₇ E₃ : Type*} [Field E₇] [Algebra k E₇]
  [FiniteDimensional k E₇] [Field E₃] [Algebra k E₃] [FiniteDimensional k E₃]

/-- **The quartic case from two points.** If `α` has degree seven and `β` degree three over `k`,
and the ten vectors `(α ^ (a + 3 b), β ^ (a + 2 b))` attached to the cubic monomials are linearly
independent over `k`, then the main statement holds in degree four. -/
theorem mainStatement_four_of_points (h7 : Module.finrank k E₇ = 7)
    (h3 : Module.finrank k E₃ = 3) {α : E₇} {β : E₃}
    (hα : LinearIndependent k fun i : Fin 7 => α ^ (i : ℕ))
    (hβ : LinearIndependent k fun i : Fin 3 => β ^ (i : ℕ))
    (hαβ : LinearIndependent k fun m : Fin 10 =>
      ((α ^ (cubicA m + 3 * cubicB m), β ^ (cubicA m + 2 * cubicB m)) : E₇ × E₃)) :
    MainStatement k 4 := by
  refine mainStatement_four_of_hypotheses (P := ![α, α ^ 3, 1]) (Q := ![β, β ^ 2, 1]) h7 h3
    (fun G hG hGP => ?_) (fun G hG hGQ => ?_) (fun G hG hGP hGQ => ?_)
  · -- no conic through `P`
    refine eq_zero_of_linearIndependent_monomials conicA conicB conicC (by decide) (by decide)
      (aeval ![α, α ^ 3, 1] : MvPolynomial (Fin 3) k →ₐ[k] E₇).toLinearMap ?_ hG hGP
    have hfun : (fun m : Fin 6 =>
        (aeval ![α, α ^ 3, 1] : MvPolynomial (Fin 3) k →ₐ[k] E₇).toLinearMap
          (X 0 ^ conicA m * X 1 ^ conicB m * X 2 ^ conicC m)) =
        (fun i : Fin 7 => α ^ (i : ℕ)) ∘ ![2, 4, 1, 6, 3, 0] := by
      funext m
      rw [AlgHom.toLinearMap_apply, aeval_monomial_three, one_pow, mul_one, ← pow_mul, ← pow_add]
      fin_cases m <;> rfl
    rw [hfun]
    exact hα.comp _ (by decide)
  · -- no line through `Q`
    refine eq_zero_of_isHomogeneous_one_of_aeval_eq_zero ?_ hG hGQ
    have hfun : (![β, β ^ 2, 1] : Fin 3 → E₃) = (fun i : Fin 3 => β ^ (i : ℕ)) ∘ ![1, 2, 0] := by
      funext m
      fin_cases m <;> simp
    rw [hfun]
    exact hβ.comp _ (by decide)
  · -- no cubic through `P` and `Q`
    refine eq_zero_of_linearIndependent_monomials cubicA cubicB cubicC (by decide) (by decide)
      ((aeval ![α, α ^ 3, 1] : MvPolynomial (Fin 3) k →ₐ[k] E₇).toLinearMap.prod
        (aeval ![β, β ^ 2, 1] : MvPolynomial (Fin 3) k →ₐ[k] E₃).toLinearMap) ?_ hG
      (Prod.ext hGP hGQ)
    convert hαβ using 2 with m
    refine Prod.ext ?_ ?_ <;>
    · change aeval _ (X 0 ^ cubicA m * X 1 ^ cubicB m * X 2 ^ cubicC m : MvPolynomial (Fin 3) k) = _
      rw [aeval_monomial_three, one_pow, mul_one, ← pow_mul, ← pow_add]

end MaximalLinearCombinations
