module

public import MaximalLinearCombinations.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Order.Bounds.Basic

/-!
# The statement of the main theorem

`MainStatement k d` says that the largest dimension of a good space of degree `d` over `k` is
`maxDim d`, that is `3` for `d = 1` and `d + 1` for `d ≥ 2`.  It is proved for every finite field
and every `d ≥ 1` as `mainStatement`.
-/

@[expose] public section

open MvPolynomial

namespace MaximalLinearCombinations

/-- The claimed maximal dimension of a good space of degree `d ≥ 1`: three in degree one, and
`d + 1` in every degree `d ≥ 2`. -/
def maxDim (d : ℕ) : ℕ := if d = 1 then 3 else d + 1

theorem maxDim_of_two_le {d : ℕ} (hd : 2 ≤ d) : maxDim d = d + 1 := by
  simp [maxDim, show d ≠ 1 by omega]

/-- The main theorem in degree `d`: the largest dimension of a good space of degree `d`
over `k` is `maxDim d`. -/
def MainStatement (k : Type*) [Field k] (d : ℕ) : Prop :=
  IsGreatest
    {n | ∃ W : Submodule k (MvPolynomial (Fin 3) k), IsGoodSpace d W ∧ Module.finrank k W = n}
    (maxDim d)

/-- `MainStatement` unfolded: a good space of dimension `maxDim d` exists, and no good space is
larger. -/
theorem mainStatement_iff {k : Type*} [Field k] {d : ℕ} :
    MainStatement k d ↔
      (∃ W : Submodule k (MvPolynomial (Fin 3) k),
        IsGoodSpace d W ∧ Module.finrank k W = maxDim d) ∧
      ∀ W : Submodule k (MvPolynomial (Fin 3) k),
        IsGoodSpace d W → Module.finrank k W ≤ maxDim d := by
  refine ⟨fun ⟨h1, h2⟩ => ⟨h1, fun W hW => h2 ⟨W, hW, rfl⟩⟩, fun ⟨h1, h2⟩ => ⟨h1, ?_⟩⟩
  rintro n ⟨W, hW, rfl⟩
  exact h2 W hW

end MaximalLinearCombinations
