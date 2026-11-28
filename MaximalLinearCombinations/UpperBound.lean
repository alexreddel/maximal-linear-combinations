module

public import MaximalLinearCombinations.Forms
public import MaximalLinearCombinations.Statement
public import Mathlib.Algebra.MvPolynomial.Equiv

/-!
# The upper bound

Over any field, a good space of degree `d ≥ 2` has dimension at most `d + 1`.

The proof restricts forms to the line `X 0 = 0` (the variable singled out by Mathlib's
`finSuccEquiv`).  A nonzero form in the kernel of the restriction is divisible by `X 0`, so it
is reducible when `d ≥ 2`.  Hence restriction is injective on a good space, and its target, the
space of binary forms of degree `d`, has dimension `d + 1`.

In degree one the bound is the dimension of the space of all linear forms, which is three.
-/

@[expose] public section

open MvPolynomial

namespace MaximalLinearCombinations

variable {k : Type*} [Field k]

/-- Restriction of a polynomial in three variables to the line `X 0 = 0`, as a polynomial in the
remaining two variables. -/
noncomputable def restrictLine : MvPolynomial (Fin 3) k →ₗ[k] MvPolynomial (Fin 2) k :=
  (Polynomial.lcoeff (MvPolynomial (Fin 2) k) 0).restrictScalars k ∘ₗ
    (finSuccEquiv k 2).toLinearMap

/-- Restriction to a line preserves the degree of a form. -/
theorem isHomogeneous_restrictLine {F : MvPolynomial (Fin 3) k} {d : ℕ}
    (hF : F.IsHomogeneous d) : (restrictLine F).IsHomogeneous d :=
  hF.finSuccEquiv_coeff_isHomogeneous 0 d (zero_add d)

/-- A polynomial that vanishes on the line `X 0 = 0` is divisible by `X 0`. -/
theorem X_zero_dvd_of_restrictLine_eq_zero {F : MvPolynomial (Fin 3) k}
    (h : restrictLine F = 0) : X 0 ∣ F := by
  obtain ⟨q, hq⟩ : Polynomial.X ∣ finSuccEquiv k 2 F := Polynomial.X_dvd_iff.mpr h
  refine ⟨(finSuccEquiv k 2).symm q, (finSuccEquiv k 2).injective ?_⟩
  simp [hq, finSuccEquiv_X_zero]

/-- A nonzero form of degree at least two that is divisible by a variable is reducible. -/
theorem not_irreducible_of_X_dvd {F : MvPolynomial (Fin 3) k} {d : ℕ} (hd : 2 ≤ d)
    (hF : F.IsHomogeneous d) (hF0 : F ≠ 0) {i : Fin 3} (h : X i ∣ F) : ¬Irreducible F := by
  intro hirr
  obtain ⟨G, rfl⟩ := h
  rcases hirr.isUnit_or_isUnit rfl with hu | hu
  · have := (isUnit_iff_totalDegree_of_isReduced.mp hu).2
    simp at this
  · obtain ⟨r, -, rfl⟩ := isUnit_iff_eq_C_of_isReduced.mp hu
    have h1 : (X i * C r : MvPolynomial (Fin 3) k).IsHomogeneous (1 + 0) :=
      (isHomogeneous_X k i).mul (isHomogeneous_C (Fin 3) r)
    have := hF.inj_right h1 hF0
    omega

/-- **The upper bound.** Over any field, a good space of degree `d ≥ 2` has dimension at
most `d + 1`. -/
theorem IsGoodSpace.finrank_le {d : ℕ} (hd : 2 ≤ d) {W : Submodule k (MvPolynomial (Fin 3) k)}
    (hW : IsGoodSpace d W) : Module.finrank k W ≤ d + 1 := by
  let f : W →ₗ[k] homogeneousSubmodule (Fin 2) k d :=
    (restrictLine.domRestrict W).codRestrict _ fun F =>
      isHomogeneous_restrictLine (hW.isHomogeneous F.2)
  have hf : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro F hF
    by_contra hF0
    have hF0' : (F : MvPolynomial (Fin 3) k) ≠ 0 := fun h => hF0 (Subtype.ext h)
    have hr : restrictLine (F : MvPolynomial (Fin 3) k) = 0 := congrArg Subtype.val hF
    exact not_irreducible_of_X_dvd hd (hW.isHomogeneous F.2) hF0'
      (X_zero_dvd_of_restrictLine_eq_zero hr) (hW.geomIrreducible F.2 hF0').irreducible
  calc Module.finrank k W
      ≤ Module.finrank k (homogeneousSubmodule (Fin 2) k d) :=
        LinearMap.finrank_le_finrank_of_injective hf
    _ = d + 1 := finrank_homogeneousSubmodule_fin_two k d

/-- A good space of degree one has dimension at most three. -/
theorem IsGoodSpace.finrank_le_three {W : Submodule k (MvPolynomial (Fin 3) k)}
    (hW : IsGoodSpace 1 W) : Module.finrank k W ≤ 3 :=
  (Submodule.finrank_mono hW.1).trans_eq (by rw [finrank_homogeneousSubmodule_fin_three]; decide)

/-- The upper bound of the main theorem: over any field, a good space of degree `d ≥ 1` has
dimension at most `maxDim d`. -/
theorem IsGoodSpace.finrank_le_maxDim {d : ℕ} (hd : 1 ≤ d)
    {W : Submodule k (MvPolynomial (Fin 3) k)} (hW : IsGoodSpace d W) :
    Module.finrank k W ≤ maxDim d := by
  obtain rfl | hd2 : d = 1 ∨ 2 ≤ d := by omega
  · exact hW.finrank_le_three
  · rw [maxDim_of_two_le hd2]
    exact hW.finrank_le hd2

end MaximalLinearCombinations
