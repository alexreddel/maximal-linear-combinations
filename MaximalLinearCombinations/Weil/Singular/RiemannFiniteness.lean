module

public import MaximalLinearCombinations.Weil.Singular.DivisorComparison
public import Mathlib.Data.Finsupp.Order

/-!
# Finite-dimensional Riemann–Roch spaces

If the valuation exponents of each nonzero element form a divisor of degree zero, a divisor of
negative degree has no nonzero section. Subtracting enough copies of a place of positive finite
degree gives a negative divisor. Restoring the copies adds only finite-dimensional residue spaces.
-/

@[expose] public section

namespace MaximalLinearCombinations.Weil

variable {E K : Type*} [Field E] [Field K] [Algebra E K]

/-- Divisor degree is monotone under the coefficientwise order. -/
theorem divisorDeg_mono {A D : Divisor E K} (hle : ∀ P, A P ≤ D P) :
    divisorDeg A ≤ divisorDeg D := by
  classical
  exact Finsupp.sum_le_sum_index hle
    (fun P _ _ _ h => mul_le_mul_of_nonneg_right h (Int.natCast_nonneg P.deg))
    (fun _ _ => zero_mul _)

/-- If nonzero functions have degree-zero valuation-exponent divisors, a divisor of negative
degree has no nonzero section. -/
theorem riemannRochSpace_eq_bot_of_divisorDeg_neg {D : Divisor E K}
    (hprincipal : ∀ t : K, t ≠ 0 → ∃ A : Divisor E K,
      divisorDeg A = 0 ∧ ∀ P, P.v t = WithZero.exp (A P))
    (hD : divisorDeg D < 0) : riemannRochSpace D = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun t ht => ?_
  by_contra ht0
  obtain ⟨A, hdeg, hA⟩ := hprincipal t ht0
  have hle (P : Place E K) : A P ≤ D P :=
    WithZero.exp_le_exp.mp ((hA P) ▸ mem_riemannRochSpace.mp ht P)
  have h := divisorDeg_mono hle
  omega

private theorem finiteDimensional_riemannRochSpace_of_sub_single_nat
    (P : Place E K) (n : ℕ) (D : Divisor E K)
    [FiniteDimensional E (P.valuationRing ⧸ P.maximalIdeal.comap P.valuationRing.subtype)]
    (hfinite : FiniteDimensional E (riemannRochSpace (D - Finsupp.single P (n : ℤ)))) :
    FiniteDimensional E (riemannRochSpace D) := by
  induction n generalizing D with
  | zero =>
    rw [Nat.cast_zero, Finsupp.single_zero, sub_zero] at hfinite
    exact hfinite
  | succ n ih =>
    have heq : D - Finsupp.single P (1 : ℤ) - Finsupp.single P (n : ℤ) =
        D - Finsupp.single P ((n + 1 : ℕ) : ℤ) := by
      rw [sub_sub, ← Finsupp.single_add, Nat.cast_add, Nat.cast_one, add_comm (1 : ℤ)]
    let _ := ih (D - Finsupp.single P 1) (heq.symm ▸ hfinite)
    exact finiteDimensional_riemannRochSpace_of_sub_single D P

/-- A single place of positive finite degree suffices to deduce finite-dimensionality of every
Riemann–Roch space from the principal divisor degree formula. -/
theorem finiteDimensional_riemannRochSpace_of_principal_degree_zero
    (hprincipal : ∀ t : K, t ≠ 0 → ∃ A : Divisor E K,
      divisorDeg A = 0 ∧ ∀ Q, Q.v t = WithZero.exp (A Q))
    (P : Place E K) (hP : 0 < P.deg)
    [FiniteDimensional E (P.valuationRing ⧸ P.maximalIdeal.comap P.valuationRing.subtype)]
    (D : Divisor E K) : FiniteDimensional E (riemannRochSpace D) := by
  let n := (divisorDeg D).toNat + 1
  let D' := D - Finsupp.single P (n : ℤ)
  have hdeg : divisorDeg D' + (n : ℤ) * P.deg = divisorDeg D := by
    rw [← divisorDeg_single, ← divisorDeg_add]
    simp [D']
  have hn : divisorDeg D < (n : ℤ) := by dsimp [n]; omega
  have hmul : (n : ℤ) ≤ (n : ℤ) * P.deg := by
    have h₁ : (1 : ℤ) ≤ P.deg := by exact_mod_cast hP
    simpa using mul_le_mul_of_nonneg_left h₁ (Int.natCast_nonneg n)
  have hbot : riemannRochSpace D' = ⊥ :=
    riemannRochSpace_eq_bot_of_divisorDeg_neg hprincipal (by omega)
  apply finiteDimensional_riemannRochSpace_of_sub_single_nat P n D
  change FiniteDimensional E (riemannRochSpace D')
  rw [hbot]
  infer_instance

/-- Over a function field with full constant field `E`, a finite-dimensional Riemann–Roch
space of the zero divisor consists of the constants and has dimension one. -/
theorem ell_zero_of_isFunctionField (hK : IsFunctionField E K)
    [FiniteDimensional E (riemannRochSpace (0 : Divisor E K))] :
    ell (0 : Divisor E K) = 1 := by
  have h_one : (1 : K) ∈ riemannRochSpace (0 : Divisor E K) :=
    mem_riemannRochSpace.mpr fun P => by simp
  have h_mul (x y : K) (hx : x ∈ riemannRochSpace (0 : Divisor E K))
      (hy : y ∈ riemannRochSpace (0 : Divisor E K)) :
      x * y ∈ riemannRochSpace (0 : Divisor E K) := by
    refine mem_riemannRochSpace.mpr fun P => ?_
    have hx' : P.v x ≤ 1 := by simpa using mem_riemannRochSpace.mp hx P
    have hy' : P.v y ≤ 1 := by simpa using mem_riemannRochSpace.mp hy P
    simpa using mul_le_one' hx' hy'
  let A := (riemannRochSpace (0 : Divisor E K)).toSubalgebra h_one h_mul
  have : FiniteDimensional E A := by
    have heq : A.toSubmodule = riemannRochSpace (0 : Divisor E K) :=
      Submodule.toSubalgebra_toSubmodule _ _ _
    exact FiniteDimensional.of_subalgebra_toSubmodule
      (heq.symm ▸ (inferInstance : FiniteDimensional E (riemannRochSpace (0 : Divisor E K))))
  let f : E →ₗ[E] riemannRochSpace (0 : Divisor E K) :=
    (Algebra.linearMap E K).codRestrict _ fun a => A.algebraMap_mem a
  have hbij : Function.Bijective f := by
    constructor
    · intro a b h
      exact (algebraMap E K).injective (congrArg Subtype.val h)
    · intro x
      have hi : IsAlgebraic E (x : K) :=
        (Algebra.IsAlgebraic.isAlgebraic (⟨x.1, x.2⟩ : A)).algHom A.val
      obtain ⟨a, ha⟩ := hK.algebraic_mem_range x hi
      exact ⟨a, Subtype.ext ha⟩
  exact (LinearEquiv.ofBijective f hbij).finrank_eq.symm.trans (Module.finrank_self E)

end MaximalLinearCombinations.Weil
