module

public import MaximalLinearCombinations.Weil.Smooth.Transcendental
public import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.SeparablyGenerated

/-!
# A separating variable for a function field

Over a perfect constant field, a one-variable function field is finite
separable over a suitable rational subfield. Its separating transcendence
basis consists of a single element.
-/

@[expose] public section

open IntermediateField

namespace MaximalLinearCombinations.Weil

variable {E K : Type*} [Field E] [Field K] [Algebra E K]

/-- A function field is essentially of finite type over its constant field. -/
theorem IsFunctionField.essFiniteType (hK : IsFunctionField E K) : Algebra.EssFiniteType E K := by
  obtain ⟨x, -, hfinite⟩ := hK.exists_transcendental
  exact Algebra.EssFiniteType.comp E E⟮x⟯ K

/-- Over perfect constants, a function field admits a separating transcendental element. -/
theorem IsFunctionField.exists_separating_transcendental [PerfectField E]
    (hK : IsFunctionField E K) :
    ∃ x : K, Transcendental E x ∧ FiniteDimensional E⟮x⟯ K ∧ Algebra.IsSeparable E⟮x⟯ K := by
  classical
  have := hK.essFiniteType
  obtain ⟨s, hs, hsep⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField E K
  obtain ⟨x₀, hx₀, -⟩ := hK.exists_transcendental
  have htr : Algebra.trdeg E K = 1 := by
    simpa using (hK.isTranscendenceBasis hx₀).lift_cardinalMk_eq_trdeg.symm
  have hcard : s.card = 1 := by
    simpa using congrArg Cardinal.toNat (hs.cardinalMk_eq_trdeg.trans htr)
  obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hcard
  have hx : Transcendental E x :=
    hs.1.transcendental (⟨x, Finset.mem_singleton_self x⟩ : ({x} : Finset K))
  have hsingle : (({x} : Finset K) : Set K) = {x} := Finset.coe_singleton x
  let separableOver (S : Set K) := Algebra.IsSeparable (adjoin E S) K
  exact ⟨x, hx, hK.finiteDimensional hx, Eq.mp (congrArg separableOver hsingle) hsep⟩

end MaximalLinearCombinations.Weil
