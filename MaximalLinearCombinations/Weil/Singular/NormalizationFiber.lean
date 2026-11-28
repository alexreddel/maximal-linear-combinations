module

public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.RingTheory.Finiteness.Nakayama
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic

/-!
# A nonzero fiber of the normalization quotient

If a globally integral element is missing from the local ring, the fiber of the normalization
quotient at that point is nonzero. Nakayama's lemma would otherwise give an annihilator of the
quotient which is invertible in the local ring.
-/

@[expose] public section

open scoped TensorProduct

namespace MaximalLinearCombinations.Weil

/-- A globally integral element outside the local ring gives a nonzero normalization fiber. -/
theorem normalizationFiber_nontrivial_of_notMem_localRing {A K : Type*} [CommRing A]
    [Field K] [Algebra A K] [Module.Finite A (integralClosure A K)] (p : Ideal A) [p.IsPrime]
    [Algebra (Localization.AtPrime p) K] [IsScalarTower A (Localization.AtPrime p) K]
    {x : K} (hx : IsIntegral A x)
    (hlocal : x ∉ Set.range (algebraMap (Localization.AtPrime p) K)) :
    Nontrivial ((A ⧸ p) ⊗[A] (integralClosure A K ⧸
      LinearMap.range (Algebra.linearMap A (integralClosure A K)))) := by
  let B := integralClosure A K
  let W : Submodule A B := LinearMap.range (Algebra.linearMap A B)
  let M := B ⧸ W
  let L := Localization.AtPrime p
  let y : B := ⟨x, hx⟩
  have : Module.Finite A M := Module.Finite.of_surjective W.mkQ W.mkQ_surjective
  change Nontrivial ((A ⧸ p) ⊗[A] M)
  by_contra h
  have := not_nontrivial_iff_subsingleton.mp h
  have htop : (⊤ : Submodule A M) ≤ p • ⊤ := by
    intro z _
    apply (Submodule.Quotient.mk_eq_zero _).mp
    exact (TensorProduct.quotTensorEquivQuotSMul M p).symm.injective (Subsingleton.elim _ _)
  obtain ⟨r, hr, hrM⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
    p (⊤ : Submodule A M) Module.Finite.fg_top htop
  have hz := hrM (W.mkQ y) Submodule.mem_top
  rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hz
  obtain ⟨a, ha⟩ := hz
  have ha' : algebraMap A K a = algebraMap A K r * x := by
    rw [← Algebra.smul_def]
    exact congrArg (fun b : B => (b : K)) ha
  have hrp : r ∉ p := by
    intro hpr
    apply Ideal.IsPrime.ne_top' (I := p)
    apply (Ideal.eq_top_iff_one _).mpr
    simpa using p.sub_mem hpr hr
  obtain ⟨u, hu⟩ := IsLocalization.map_units L (⟨r, hrp⟩ : p.primeCompl)
  change (u : L) = algebraMap A L r at hu
  apply hlocal
  refine ⟨(↑(u⁻¹) : L) * algebraMap A L a, ?_⟩
  rw [map_mul, ← IsScalarTower.algebraMap_apply A L K a, ha',
    IsScalarTower.algebraMap_apply A L K r, ← hu, ← mul_assoc, ← map_mul]
  simp

end MaximalLinearCombinations.Weil
