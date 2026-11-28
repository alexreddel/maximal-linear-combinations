module

public import MaximalLinearCombinations.Weil.Smooth.PoleDivisor
public import MaximalLinearCombinations.Weil.Smooth.RationalPlace

/-!
# Finiteness of the degree-one places

For a transcendental `x`, every degree-one place is a pole of `x` or a zero
of the nonzero function `x ^ q - x`, where `q` is the size of the constant field.
-/

@[expose] public section

namespace MaximalLinearCombinations.Weil

variable {E K : Type*} [Field E] [Finite E] [Field K] [Algebra E K]

/-- A function field over a finite field has finitely many degree-one places. -/
theorem finite_degreeOnePlaces (hK : IsFunctionField E K) : (degreeOnePlaces E K).Finite := by
  let := Fintype.ofFinite E
  obtain ⟨x, hx, _⟩ := hK.exists_transcendental
  have hq : 1 < Fintype.card E := Fintype.one_lt_card
  have hf : x ^ Fintype.card E - x ≠ 0 := by
    intro h
    refine hx ⟨Polynomial.X ^ Fintype.card E - Polynomial.X, sub_ne_zero.mpr ?_, ?_⟩
    · intro heq
      have hdegree := congrArg Polynomial.natDegree heq
      exact hq.ne' (by simpa using hdegree)
    · simpa using h
  refine ((finite_poles hK x).union (finite_zeros hK hf)).subset fun P hP => ?_
  rcases le_or_gt (P.v x) 1 with h | h
  · exact Or.inr (P.v_pow_card_sub_lt_one hP h)
  · exact Or.inl h

end MaximalLinearCombinations.Weil
