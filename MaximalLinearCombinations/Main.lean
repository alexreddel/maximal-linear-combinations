module

public import MaximalLinearCombinations.DegreeFour
public import MaximalLinearCombinations.DegreeOne
public import MaximalLinearCombinations.DegreeThree
public import MaximalLinearCombinations.DegreeTwo
public import MaximalLinearCombinations.HighDegree.Inequality
public import MaximalLinearCombinations.HighDegree.LineCount
public import MaximalLinearCombinations.HighDegree.PointSuffices
public import MaximalLinearCombinations.Weil.Singular.PlaneBound

/-!
# The main theorem

Over a finite field `k`, the largest dimension of a `k`-space of forms of degree `d` in three
variables, all of whose nonzero members are irreducible over the algebraic closure, is `3` for
`d = 1` and `d + 1` for `d ≥ 2`.

Degrees one to four are done by explicit constructions.  For `d ≥ 5` we find a good point by
counting, using the point bound for plane curves (`pointBound`) and an upper bound for the number
of geometrically irreducible forms of each degree.
-/

@[expose] public section

namespace MaximalLinearCombinations

/-- The main theorem in degrees at least five. -/
theorem mainStatement_of_five_le (k : Type*) [Field k] [Finite k] {d : ℕ} (hd : 5 ≤ d) :
    MainStatement k d := by
  have := Fintype.ofFinite k
  obtain ⟨I, hI, hineq⟩ : ∃ I : ℕ → ℕ, (∀ m, (irrForms k m).card ≤ I m) ∧
      CountIneq (Fintype.card k) d I := by
    obtain h2 | h3 : Fintype.card k = 2 ∨ 3 ≤ Fintype.card k := by
      have := Fintype.one_lt_card (α := k)
      omega
    · exact ⟨irrBoundTwo d, card_irrForms_le_irrBoundTwo h2 (by omega), h2 ▸ countIneq_two hd⟩
    · refine ⟨fun m => Fintype.card k ^ (m + 2).choose 2 - 1, fun m => ?_,
        countIneq_of_three_le h3 hd⟩
      have := card_irrForms_add_one_le (k := k) m
      beta_reduce
      omega
  obtain ⟨E, _, _, _, P, hn, hP⟩ :=
    existsGoodPoint_of_countIneq k (pointBound k) (by omega) I hI hineq
  exact mainStatement_of_isGoodPoint (by omega) hn hP

/-- **The main theorem**: over a finite field `k`, the largest dimension of a space of degree-`d`
forms in three variables whose nonzero members are all irreducible over the algebraic closure is
`3` for `d = 1` and `d + 1` for `d ≥ 2`. -/
theorem mainStatement (k : Type*) [Field k] [Finite k] {d : ℕ} (hd : 1 ≤ d) :
    MainStatement k d := by
  obtain rfl | rfl | rfl | rfl | hd5 : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ 5 ≤ d := by omega
  · exact mainStatement_one
  · exact mainStatement_two k
  · exact mainStatement_three k
  · exact mainStatement_four k
  · exact mainStatement_of_five_le k hd5

end MaximalLinearCombinations
