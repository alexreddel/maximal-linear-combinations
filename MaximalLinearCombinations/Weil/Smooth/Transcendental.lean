module

public import MaximalLinearCombinations.Weil.Interface
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# Every transcendental element of a function field gives a finite extension

If `K/E` is a function field (`IsFunctionField E K`), then `K` is a finite extension of `E(x)`
for every `x ∈ K` transcendental over `E`, and not only for the element given by the definition.
The proof goes through transcendence bases: `K` has transcendence degree one over `E`, so `{x}`
is a transcendence basis, and `K` is generated over `E(x)` by finitely many algebraic elements.
-/

@[expose] public section

open IntermediateField

namespace MaximalLinearCombinations.Weil

variable {E K : Type*} [Field E] [Field K] [Algebra E K]

theorem IsFunctionField.isTranscendenceBasis (hK : IsFunctionField E K) {x : K}
    (hx : Transcendental E x) : IsTranscendenceBasis E (fun _ : Unit => x) := by
  obtain ⟨x₀, hx₀, hfin⟩ := hK.exists_transcendental
  have hb₀ : IsTranscendenceBasis E (fun _ : Unit => x₀) := by
    refine (AlgebraicIndependent.isTranscendenceBasis_iff_isAlgebraic
      (algebraicIndependent_unique_type_iff.mpr hx₀)).mpr ?_
    rw [Set.range_const, ← isAlgebraic_adjoin_iff_top]
    infer_instance
  have htr : Algebra.trdeg E K = 1 := by
    simpa using hb₀.lift_cardinalMk_eq_trdeg.symm
  refine AlgebraicIndependent.isTranscendenceBasis_of_lift_trdeg_le_of_finite
    (algebraicIndependent_unique_type_iff.mpr hx) ?_
  rw [htr]
  simp

theorem IsFunctionField.isAlgebraic (hK : IsFunctionField E K) {x : K}
    (hx : Transcendental E x) : Algebra.IsAlgebraic E⟮x⟯ K := by
  have := (hK.isTranscendenceBasis hx).isAlgebraic_field
  rwa [Set.range_const] at this

/-- `K` is finite over `E(x)` for every transcendental `x`. -/
theorem IsFunctionField.finiteDimensional (hK : IsFunctionField E K) {x : K}
    (hx : Transcendental E x) : FiniteDimensional E⟮x⟯ K := by
  have halg := hK.isAlgebraic hx
  obtain ⟨x₀, -, hfin⟩ := hK.exists_transcendental
  let b := Module.finBasis E⟮x₀⟯ K
  set S : Set K := insert x₀ (Set.range b)
  have hSfin : S.Finite := (Set.finite_range b).insert x₀
  have : Finite S := hSfin.to_subtype
  have hfd : FiniteDimensional E⟮x⟯ (adjoin E⟮x⟯ S) :=
    finiteDimensional_adjoin fun y _ => (halg.isAlgebraic y).isIntegral
  have htop : adjoin E⟮x⟯ S = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have hx₀ : E⟮x₀⟯ ≤ (adjoin E⟮x⟯ S).restrictScalars E := by
      rw [adjoin_simple_le_iff]
      exact subset_adjoin _ _ (Set.mem_insert _ _)
    rw [← b.sum_repr y]
    refine sum_mem fun i _ => ?_
    rw [Algebra.smul_def]
    exact mul_mem (hx₀ (b.repr y i).2) (subset_adjoin _ _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
  rw [htop] at hfd
  exact (IntermediateField.topEquiv (F := E⟮x⟯) (E := K)).toLinearEquiv.finiteDimensional

/-- An element of a function field that is algebraic over `E` lies in `E`; so every element
outside `E` is transcendental. -/
theorem IsFunctionField.transcendental_of_notMem (hK : IsFunctionField E K) {x : K}
    (hx : x ∉ Set.range (algebraMap E K)) : Transcendental E x :=
  fun h => hx (hK.algebraic_mem_range x h)

end MaximalLinearCombinations.Weil
