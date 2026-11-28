module

public import MaximalLinearCombinations.Cubic.CharTwo
public import MaximalLinearCombinations.Cubic.Family
public import MaximalLinearCombinations.UpperBound

/-!
# Degree three

The degree-three case of the main theorem: over a finite field, the largest good space of cubics
has dimension four.  The space comes from the trace–norm family when the field has more than two
elements, and from an explicit family of four cubics over the field with two elements.
-/

@[expose] public section

open MvPolynomial

namespace MaximalLinearCombinations

/-- **The main theorem in degree three**: over a finite field, the largest dimension of a
good space of cubics is four. -/
theorem mainStatement_three (k : Type*) [Field k] [Finite k] : MainStatement k 3 := by
  have h2 : 2 ≤ Nat.card k := Finite.one_lt_card
  obtain ⟨W, hW, hfin⟩ : ∃ W : Submodule k (MvPolynomial (Fin 3) k),
      IsGoodSpace 3 W ∧ Module.finrank k W = 4 := by
    rcases eq_or_lt_of_le h2 with h | h
    · exact CharTwo.exists_isGoodSpace_three h.symm
    · exact exists_isGoodSpace_three k h
  exact mainStatement_iff.mpr ⟨⟨W, hW, by rw [hfin, maxDim_of_two_le (by norm_num)]⟩,
    fun W' hW' => hW'.finrank_le_maxDim (by norm_num)⟩

end MaximalLinearCombinations
