module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Normalized factors of the zeta numerator

A polynomial with constant coefficient one splits into factors of the form
`1 - C α * X` over an algebraically closed field. Coefficient extension
from the integers to the complex numbers gives this factorization for the
formal zeta identity.
-/

@[expose] public section

namespace MaximalLinearCombinations.Weil

open Polynomial

private theorem exists_indexed_roots {F : Type*} [Field F] [IsAlgClosed F] (p : Polynomial F) :
    ∃ β : Fin p.natDegree → F, (∀ i, β i ∈ p.roots) ∧
      p = C p.leadingCoeff * ∏ i, (X - C (β i)) := by
  have hs := IsAlgClosed.splits p
  let roots := p.roots.toList
  have hlength : roots.length = p.natDegree := by
    rw [Multiset.length_toList, ← hs.natDegree_eq_card_roots]
  rw [← hlength]
  refine ⟨fun i => roots[i.val], ?_, ?_⟩
  · intro i
    exact Multiset.mem_toList.mp (List.getElem_mem i.isLt)
  · have hprod : (∏ i : Fin roots.length, (X - C roots[i.val])) =
        (p.roots.map (X - C ·)).prod := by
      rw [← List.prod_ofFn, List.ofFn_getElem_eq_map roots (fun r : F => X - C r),
        ← Multiset.prod_coe, ← Multiset.map_coe]
      rw [Multiset.coe_toList]
    rw [hprod]
    exact hs.eq_prod_roots

/-- Over an algebraically closed field, a polynomial with constant coefficient one
has one normalized linear factor for each root counted with multiplicity. -/
theorem exists_normalized_linear_factors {F : Type*} [Field F] [IsAlgClosed F]
    (p : Polynomial F) (hp : p.coeff 0 = 1) :
    ∃ α : Fin p.natDegree → F, p = ∏ i, (1 - C (α i) * X) := by
  obtain ⟨β, hβ, hfact⟩ := exists_indexed_roots p
  have hb (i : Fin p.natDegree) : β i ≠ 0 := by
    intro hz
    have hroot := isRoot_of_mem_roots (hβ i)
    rw [hz, IsRoot, ← coeff_zero_eq_eval_zero, hp] at hroot
    exact one_ne_zero hroot
  have hscale : p.leadingCoeff * (∏ i, -β i) = 1 := by
    calc
      _ = (C p.leadingCoeff * ∏ i, (X - C (β i))).eval 0 := by simp [eval_prod]
      _ = p.eval 0 := by rw [← hfact]
      _ = 1 := by rwa [← coeff_zero_eq_eval_zero]
  have hlin (i : Fin p.natDegree) :
      X - C (β i) = C (-β i) * (1 - C ((β i)⁻¹) * X) := by
    have hc : C (-β i) * C ((β i)⁻¹) = (-1 : Polynomial F) := by
      rw [← map_mul, neg_mul, mul_inv_cancel₀ (hb i), map_neg, map_one]
    rw [mul_sub, mul_one, ← mul_assoc, hc, neg_one_mul, map_neg]
    ring
  refine ⟨fun i => (β i)⁻¹, ?_⟩
  calc
    p = C p.leadingCoeff * ∏ i, (X - C (β i)) := hfact
    _ = C p.leadingCoeff * ((∏ i, C (-β i)) * ∏ i, (1 - C ((β i)⁻¹) * X)) := by
      simp_rw [hlin, Finset.prod_mul_distrib]
    _ = _ := by rw [← mul_assoc, ← map_prod, ← map_mul, hscale, map_one, one_mul]

/-- A zeta identity with an integral numerator of constant coefficient one gives the
corresponding complex power series identity with normalized linear factors. -/
theorem exists_zetaSeries_factors (a : ℕ → ℤ) (q : ℤ) (p : Polynomial ℤ) (hp : p.coeff 0 = 1)
    (h : PowerSeries.mk a * (1 - PowerSeries.X) *
      (1 - PowerSeries.C q * PowerSeries.X) = (p : PowerSeries ℤ)) :
    ∃ α : Fin p.natDegree → ℂ,
      PowerSeries.mk (fun n => (a n : ℂ)) * (1 - PowerSeries.X) *
        (1 - PowerSeries.C (q : ℂ) * PowerSeries.X) =
      ∏ i, (1 - PowerSeries.C (α i) * PowerSeries.X) := by
  let f := Int.castRingHom ℂ
  have hdeg : (p.map f).natDegree = p.natDegree :=
    natDegree_map_eq_of_injective (show Function.Injective f from Int.cast_injective) p
  have hpℂ : (p.map f).coeff 0 = 1 := by rw [coeff_map, hp, map_one]
  rw [← hdeg]
  obtain ⟨α, hα⟩ := exists_normalized_linear_factors (p.map f) hpℂ
  refine ⟨α, ?_⟩
  have hmk : PowerSeries.map f (PowerSeries.mk a) = PowerSeries.mk (fun n => (a n : ℂ)) := by
    ext n
    simp [f]
  have hc := congrArg (PowerSeries.map f) h
  simp only [map_mul, map_sub, map_one, PowerSeries.map_X, PowerSeries.map_C,
    ← Polynomial.polynomial_map_coe, hmk] at hc
  refine hc.trans ?_
  simpa only [map_prod, map_mul, map_sub, map_one, coeToPowerSeries.ringHom_apply, coe_C, coe_X]
    using congrArg (coeToPowerSeries.ringHom (R := ℂ)) hα

end MaximalLinearCombinations.Weil
