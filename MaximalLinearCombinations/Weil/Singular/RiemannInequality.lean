module

public import MaximalLinearCombinations.Weil.Smooth.RiemannRochSpace
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Imposing a vanishing condition at a place

Decreasing a divisor by one at a place imposes at most as many conditions as the dimension
of the residue field. These estimates allow a lower bound on a large Riemann–Roch space
to descend to smaller divisors.
-/

@[expose] public section

namespace MaximalLinearCombinations.Weil

variable {E K : Type*} [Field E] [Field K] [Algebra E K]

private theorem sub_single_le (D : Divisor E K) (P : Place E K) :
    ∀ Q, (D - Finsupp.single P 1 : Divisor E K) Q ≤ D Q := by
  classical
  intro Q
  by_cases h : P = Q
  · subst Q
    simp
  · simp [h]

private def leadingTerm (D : Divisor E K) (P : Place E K) (t : K)
    (ht : P.v t = WithZero.exp (-D P)) :
    riemannRochSpace D →ₗ[E] P.valuationRing := by
  refine LinearMap.codRestrict _ ((LinearMap.mul E K t).domRestrict _) ?_
  intro x
  change P.v (t * (x : K)) ≤ 1
  rw [map_mul, ht]
  calc
    WithZero.exp (-D P) * P.v (x : K) ≤
        WithZero.exp (-D P) * WithZero.exp (D P) := by
      gcongr
      exact mem_riemannRochSpace.mp x.2 P
    _ = 1 := by rw [← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero]

private theorem ker_leadingTerm_residue (D : Divisor E K) (P : Place E K) (t : K)
    (ht : P.v t = WithZero.exp (-D P)) :
    LinearMap.ker ((P.maximalIdeal.comap P.valuationRing.subtype).mkQ ∘ₗ
        leadingTerm D P t ht) =
      (riemannRochSpace (D - Finsupp.single P 1)).comap (riemannRochSpace D).subtype := by
  classical
  ext x
  have hlt : P.v (t * (x : K)) < 1 ↔ P.v (x : K) < WithZero.exp (D P) := by
    rw [map_mul, ht, ← WithZero.exp_zero (M := ℤ), ← neg_add_cancel (D P),
      WithZero.exp_add, mul_lt_mul_iff_right₀ (WithZero.exp_pos (a := -D P))]
  have hsucc : P.v (x : K) < WithZero.exp (D P) ↔
      P.v (x : K) ≤ WithZero.exp (D P - 1) := by
    obtain hv | hv := eq_or_ne (P.v (x : K)) 0
    · simp [hv]
    · rw [← WithZero.exp_log hv, WithZero.exp_lt_exp, WithZero.exp_le_exp]
      omega
  rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  change P.v (t * (x : K)) < 1 ↔ (x : K) ∈ riemannRochSpace (D - Finsupp.single P 1)
  rw [hlt, hsucc, mem_riemannRochSpace]
  constructor
  · intro hx Q
    by_cases h : P = Q
    · subst Q
      simpa using hx
    · simpa [Finsupp.single_apply, h] using mem_riemannRochSpace.mp x.2 Q
  · intro h
    simpa using h P

/-- If the residue space is finite-dimensional, increasing a divisor by one copy of a place
preserves finite-dimensionality of the Riemann–Roch space. -/
theorem finiteDimensional_riemannRochSpace_of_sub_single (D : Divisor E K) (P : Place E K)
    [FiniteDimensional E (riemannRochSpace (D - Finsupp.single P 1))]
    [FiniteDimensional E (P.valuationRing ⧸ P.maximalIdeal.comap P.valuationRing.subtype)] :
    FiniteDimensional E (riemannRochSpace D) := by
  obtain ⟨t, ht⟩ := P.surjective (WithZero.exp (-D P))
  let f := (P.maximalIdeal.comap P.valuationRing.subtype).mkQ ∘ₗ leadingTerm D P t ht
  have : FiniteDimensional E (LinearMap.ker f) := by
    rw [show LinearMap.ker f = _ from ker_leadingTerm_residue D P t ht]
    exact Module.Finite.equiv (Submodule.comapSubtypeEquivOfLe
      (riemannRochSpace_mono (sub_single_le D P))).symm
  have : FiniteDimensional E (riemannRochSpace D ⧸ LinearMap.ker f) :=
    Module.Finite.equiv f.quotKerEquivRange.symm
  exact Module.Finite.of_submodule_quotient (LinearMap.ker f)

/-- Removing one copy of a place costs at most its residue-field degree. -/
theorem ell_le_ell_sub_single_add_deg (D : Divisor E K) (P : Place E K)
    [FiniteDimensional E (riemannRochSpace D)]
    [FiniteDimensional E (P.valuationRing ⧸ P.maximalIdeal.comap P.valuationRing.subtype)] :
    ell D ≤ ell (D - Finsupp.single P 1) + P.deg := by
  obtain ⟨t, ht⟩ := P.surjective (WithZero.exp (-D P))
  let f := (P.maximalIdeal.comap P.valuationRing.subtype).mkQ ∘ₗ leadingTerm D P t ht
  have hker : Module.finrank E (LinearMap.ker f) = ell (D - Finsupp.single P 1) := by
    rw [show LinearMap.ker f = _ from ker_leadingTerm_residue D P t ht]
    exact (Submodule.comapSubtypeEquivOfLe
      (riemannRochSpace_mono (sub_single_le D P))).finrank_eq
  have hrange : Module.finrank E (LinearMap.range f) ≤ P.deg :=
    Submodule.finrank_le _
  have hdim := f.finrank_range_add_finrank_ker
  change ell D ≤ _
  unfold ell at *
  omega

end MaximalLinearCombinations.Weil
