module

public import MaximalLinearCombinations.Weil.Interface
import Mathlib.FieldTheory.RatFunc.IntermediateField

/-!
# The rational subfield as a function field

A transcendental element generates a function field with full constants `E`.
Its canonical generator inside the subfield has extension degree one.
-/

@[expose] public section

open IntermediateField

namespace MaximalLinearCombinations.Weil

variable {E K : Type*} [Field E] [Field K] [Algebra E K]

/-- The canonical generator generates the entire rational subfield. -/
theorem adjoin_simple_gen_eq_top (x : K) :
    E⟮AdjoinSimple.gen E x⟯ = (⊤ : IntermediateField E E⟮x⟯) := by
  apply IntermediateField.map_injective (E⟮x⟯).val
  rw [adjoin_map, Set.image_singleton, ← AlgHom.fieldRange_eq_map,
    IntermediateField.fieldRange_val]
  rfl

theorem transcendental_adjoin_simple_gen {x : K} (hx : Transcendental E x) :
    Transcendental E (AdjoinSimple.gen E x) := by
  change Transcendental E (algebraMap E⟮x⟯ K (AdjoinSimple.gen E x)) at hx
  exact (transcendental_algebraMap_iff (algebraMap E⟮x⟯ K).injective).mp hx

theorem finrank_adjoin_simple_gen_eq_one (x : K) :
    Module.finrank E⟮AdjoinSimple.gen E x⟯ E⟮x⟯ = 1 := by
  rw [adjoin_simple_gen_eq_top]
  exact IntermediateField.finrank_top

/-- A rational subfield has full constants and is a function field of one variable. -/
theorem isFunctionField_adjoin_simple {x : K} (hx : Transcendental E x) :
    IsFunctionField E E⟮x⟯ := by
  have hfinite : FiniteDimensional E⟮AdjoinSimple.gen E x⟯ E⟮x⟯ :=
    FiniteDimensional.of_finrank_pos ((finrank_adjoin_simple_gen_eq_one (E := E) x) ▸ zero_lt_one)
  refine ⟨⟨AdjoinSimple.gen E x, transcendental_adjoin_simple_gen hx, hfinite⟩, ?_⟩
  intro y hy
  let e := RatFunc.algEquivOfTranscendental x hx
  have hy' : IsAlgebraic E (e.symm y) :=
    (isAlgebraic_algHom_iff e.symm.toAlgHom e.symm.injective).mpr hy
  obtain ⟨c, hc⟩ : ∃ c : E, e.symm y = RatFunc.C c := by
    by_contra h
    exact RatFunc.transcendental_of_ne_C (e.symm y) h hy'
  refine ⟨c, ?_⟩
  rw [← e.commutes, RatFunc.algebraMap_eq_C, ← hc, e.apply_symm_apply]

end MaximalLinearCombinations.Weil
