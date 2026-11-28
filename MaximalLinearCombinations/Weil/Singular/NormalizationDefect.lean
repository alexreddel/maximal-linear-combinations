module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.RingTheory.Ideal.Quotient.ChineseRemainder
public import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Independent classes contributed by singular points

Chinese remaindering makes the contribution from each closed point independent of
the others. For the normalization quotient, the residue modules are the fibers of
the defect of normality.
-/

@[expose] public section

open Function
open scoped TensorProduct

namespace MaximalLinearCombinations.Weil

/-- Any module with nonzero fibers at the indicated comaximal ideals has one independent
class over the base field for each ideal. -/
theorem exists_independent_defect_classes
    (E : Type*) [Field E] {A : Type*} [CommRing A] [Algebra E A]
    {M : Type*} [AddCommGroup M] [Module A M] [Module E M] [IsScalarTower E A M]
    {ι : Type*} [Finite ι] (I : ι → Ideal A)
    (hI : Pairwise (IsCoprime on I)) (hdefect : ∀ i, Nontrivial ((A ⧸ I i) ⊗[A] M)) :
    ∃ x : ι → M, LinearIndependent E x := by
  classical
  let _ := Fintype.ofFinite ι
  let f (i : ι) := TensorProduct.mk A (A ⧸ I i) M 1
  have hs : ∀ y : ∀ i, (A ⧸ I i) ⊗[A] M, ∃ x : M, ∀ i, f i x = y i := by
    intro y
    obtain ⟨x, hx⟩ := Ideal.pi_tensorProductMk_quotient_surjective M I hI y
    exact ⟨x, congrFun hx⟩
  have hn (i : ι) : ∃ v : (A ⧸ I i) ⊗[A] M, v ≠ 0 := by
    have := hdefect i
    exact exists_ne 0
  choose v hv using hn
  choose x hx using fun i => hs (Pi.single i (v i))
  refine ⟨x, Fintype.linearIndependent_iff.mpr ?_⟩
  intro a ha i
  let fE := (f i).restrictScalars E
  have hz := congrArg fE ha
  simp only [map_sum, map_smul, map_zero] at hz
  change (∑ j, a j • f i (x j)) = 0 at hz
  rw [Fintype.sum_eq_single i] at hz
  · rw [hx, Pi.single_eq_same] at hz
    exact (smul_eq_zero.mp hz).resolve_right (hv i)
  · intro j hj
    rw [hx, Pi.single_eq_of_ne hj.symm, smul_zero]

/-- Independent classes modulo a subspace count as additional dimensions in any larger
space containing representatives of them. -/
theorem finrank_add_card_le_of_independent_mod
    {E M ι : Type*} [Field E] [AddCommGroup M] [Module E M] [Fintype ι]
    {W L : Submodule E M} [FiniteDimensional E L] (hWL : W ≤ L)
    {x : ι → M} (hx : ∀ i, x i ∈ L) (hi : LinearIndependent E (W.mkQ ∘ x)) :
    Module.finrank E W + Fintype.card ι ≤ Module.finrank E L := by
  let f := W.mkQ.comp L.subtype
  let y (i : ι) : LinearMap.range f := ⟨f ⟨x i, hx i⟩, ⟨⟨x i, hx i⟩, rfl⟩⟩
  have hy : LinearIndependent E y := LinearIndependent.of_comp (LinearMap.range f).subtype hi
  have hcard := hy.fintype_card_le_finrank
  have hker : LinearMap.ker f = W.comap L.subtype := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
  have hd := f.finrank_range_add_finrank_ker
  rw [hker, (Submodule.comapSubtypeEquivOfLe hWL).finrank_eq] at hd
  omega

end MaximalLinearCombinations.Weil
