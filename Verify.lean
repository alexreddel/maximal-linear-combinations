import MaximalLinearCombinations

/-!
# Checking the result

Run `lake env lean Verify.lean` after `lake build`, or open this file in an editor with the Lean
extension.

The first part prints the main theorems and the definitions they use, so that you can read
exactly what is proved.  The second part lists the axioms each theorem depends on.  The
`#guard_msgs` commands make this file fail to check if any axiom other than Lean's three standard
ones appears, for example `sorryAx` from an unfinished proof.
-/

open MaximalLinearCombinations

/-! ## What the theorems say -/

#check @mainStatement
#print MainStatement
#print maxDim
#print IsGoodSpace
#print GeomIrreducible
#check @asgarli_ghioca_conjecture'

/-! ## What the proofs depend on -/

#print axioms mainStatement
#print axioms asgarli_ghioca_conjecture
#print axioms asgarli_ghioca_conjecture'

/-! The same checks again, now failing unless the list is exactly the three standard axioms. -/

/--
info: 'MaximalLinearCombinations.mainStatement' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms mainStatement

/--
info: 'MaximalLinearCombinations.asgarli_ghioca_conjecture' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms asgarli_ghioca_conjecture

/--
info: 'MaximalLinearCombinations.asgarli_ghioca_conjecture'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms asgarli_ghioca_conjecture'
