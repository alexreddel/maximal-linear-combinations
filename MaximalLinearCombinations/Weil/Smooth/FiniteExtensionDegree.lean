module

public import Mathlib.FieldTheory.Finite.Extension

/-!
# Finite extensions of prescribed degree

A finite field has a finite extension of each positive degree. Mathlib constructs the
extension using the characteristic of the base field.
-/

@[expose] public section

namespace MaximalLinearCombinations.Weil

/-- A finite field has a finite extension of every positive degree. -/
theorem exists_finiteExtension_finrank (E : Type*) [Field E] [Finite E] (n : ℕ)
    (hn : 0 < n) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra E F) (_ : Finite F),
      Module.finrank E F = n := by
  let : Fact (ringChar E).Prime := ⟨CharP.char_is_prime E (ringChar E)⟩
  let : NeZero n := ⟨hn.ne'⟩
  exact ⟨FiniteField.Extension E (ringChar E) n, inferInstance, inferInstance, inferInstance,
    FiniteField.finrank_extension E (ringChar E) n⟩

end MaximalLinearCombinations.Weil
