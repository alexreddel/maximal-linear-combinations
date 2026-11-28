module

public import MaximalLinearCombinations.Quartic.CertFive
public import MaximalLinearCombinations.Quartic.CertSeven
public import MaximalLinearCombinations.Quartic.CertThree
public import MaximalLinearCombinations.Quartic.CertTwo
public import MaximalLinearCombinations.Quartic.Counting

/-!
# Degree four

The degree-four case of the main theorem: over a finite field, the largest good space of quartics
has dimension five.  Fields with at least eight elements are handled by a counting argument, and
the fields with 2, 3, 4, 5 and 7 elements by explicit certificates.
-/

@[expose] public section

namespace MaximalLinearCombinations

/-- **The main theorem in degree four**: over a finite field, the largest dimension of a
good space of quartics is five. -/
theorem mainStatement_four (k : Type*) [Field k] [Finite k] : MainStatement k 4 := by
  by_cases h8 : 8 ≤ Nat.card k
  · exact mainStatement_four_of_card_ge k h8
  have h2 : 2 ≤ Nat.card k := Finite.one_lt_card
  obtain h | h | h | h | h | h : Nat.card k = 2 ∨ Nat.card k = 3 ∨ Nat.card k = 4 ∨
      Nat.card k = 5 ∨ Nat.card k = 6 ∨ Nat.card k = 7 := by omega
  · exact CertTwo.mainStatement_four_card_two k h
  · exact CertThree.mainStatement_four_card_three k h
  · exact CertTwo.mainStatement_four_card_four k h
  · exact CertFive.mainStatement_four_card_five k h
  · -- a finite field has prime-power order, and six is not a prime power
    have := Fintype.ofFinite k
    have hk := FiniteField.isPrimePow_card k
    rw [← Nat.card_eq_fintype_card, h] at hk
    exact absurd hk (by decide)
  · exact CertSeven.mainStatement_four_card_seven k h

end MaximalLinearCombinations
