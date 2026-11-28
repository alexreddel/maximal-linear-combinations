module

public import MaximalLinearCombinations.Forms
public import MaximalLinearCombinations.HomogeneousFactor
public import MaximalLinearCombinations.Weil.Singular.AffineEquation
public import MaximalLinearCombinations.Weil.Singular.AffinePlaces
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The dimension of forms modulo a plane equation

In degrees at least the degree of the equation, the kernel consists exactly of homogeneous
multiples of the equation. The dimension of the image is the plane curve Hilbert polynomial.
-/

@[expose] public section

open MvPolynomial

namespace MaximalLinearCombinations.Weil

variable {E M : Type*} [Field E] [AddCommGroup M] [Module E M]

/-- A linear map on degree-`n` forms whose kernel is divisibility by a degree-`m` equation
has the dimension of the degree-`n` piece of the homogeneous coordinate ring. -/
theorem finrank_range_of_plane_equation
    {F : MvPolynomial (Fin 3) E} {m n : ℕ} (hF : F.IsHomogeneous m) (hF0 : F ≠ 0)
    (hmn : m ≤ n) (T : MvPolynomial (Fin 3) E →ₗ[E] M)
    (hker : ∀ G : MvPolynomial (Fin 3) E, G.IsHomogeneous n → (T G = 0 ↔ F ∣ G)) :
    Module.finrank E (LinearMap.range (T.domRestrict (homogeneousSubmodule (Fin 3) E n))) +
      (n - m + 2).choose 2 = (n + 2).choose 2 := by
  let t := T.domRestrict (homogeneousSubmodule (Fin 3) E n)
  let u : homogeneousSubmodule (Fin 3) E (n - m) →ₗ[E]
      homogeneousSubmodule (Fin 3) E n :=
    ((LinearMap.mul E _ F).domRestrict _).codRestrict _ fun G => by
      change (F * (G : MvPolynomial (Fin 3) E)).IsHomogeneous n
      simpa only [Nat.add_sub_of_le hmn] using hF.mul G.2
  let v : homogeneousSubmodule (Fin 3) E (n - m) →ₗ[E] LinearMap.ker t :=
    u.codRestrict _ fun G => LinearMap.mem_ker.mpr ((hker _ (u G).2).mpr ⟨G, rfl⟩)
  have hv : Function.Bijective v := by
    constructor
    · intro G H hGH
      apply Subtype.ext
      exact mul_left_cancel₀ hF0 (congrArg (fun a : LinearMap.ker t =>
        ((a : homogeneousSubmodule (Fin 3) E n) : MvPolynomial (Fin 3) E)) hGH)
    · intro G
      have hG := (G : homogeneousSubmodule (Fin 3) E n).2
      obtain ⟨H, hdiv⟩ := (hker _ hG).mp (LinearMap.mem_ker.mp G.2)
      have hH : H.IsHomogeneous (n - m) := by
        by_cases hH0 : H = 0
        · exact hH0 ▸ isHomogeneous_zero _ _ _
        rw [hdiv] at hG
        have ⟨_, hh, hd⟩ := isHomogeneous_of_mul hG (mul_ne_zero hF0 hH0)
        have hFm := hF.totalDegree hF0
        have he : H.totalDegree = n - m := by omega
        exact he ▸ hh
      exact ⟨⟨H, hH⟩, Subtype.ext (Subtype.ext hdiv.symm)⟩
  have he := (LinearEquiv.ofBijective v hv).finrank_eq
  rw [finrank_homogeneousSubmodule_fin_three] at he
  have hdim := t.finrank_range_add_finrank_ker
  rw [← he, finrank_homogeneousSubmodule_fin_three] at hdim
  exact hdim

theorem twice_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]

/-- The Hilbert polynomial of a plane curve of degree `m`, with its arithmetic genus. -/
theorem finrank_range_of_plane_equation_eq
    {F : MvPolynomial (Fin 3) E} {m n : ℕ} (hm : 2 ≤ m)
    (hF : F.IsHomogeneous m) (hF0 : F ≠ 0) (hmn : m ≤ n)
    (T : MvPolynomial (Fin 3) E →ₗ[E] M)
    (hker : ∀ G : MvPolynomial (Fin 3) E, G.IsHomogeneous n → (T G = 0 ↔ F ∣ G)) :
    (Module.finrank E
      (LinearMap.range (T.domRestrict (homogeneousSubmodule (Fin 3) E n))) : ℤ) =
      (m : ℤ) * n + 1 - ((m - 1).choose 2 : ℤ) := by
  have h := finrank_range_of_plane_equation hF hF0 hmn T hker
  have h₁ := twice_choose_two (n + 2)
  have h₂ := twice_choose_two (n - m + 2)
  have h₃ := twice_choose_two (m - 1)
  zify [hmn, show 1 ≤ m by omega, show 1 ≤ m - 1 by omega,
    show 1 ≤ n + 2 by omega, show 1 ≤ n - m + 2 by omega] at h h₁ h₂ h₃
  nlinarith only [h, h₁, h₂, h₃]

/-- The map from forms to the coordinate ring of the affine chart of the plane curve. -/
noncomputable def affineFormMap (F : MvPolynomial (Fin 3) E) :
    MvPolynomial (Fin 3) E →ₐ[E] AffineCoordinateRing (dehomogenize E F) :=
  (Ideal.Quotient.mkₐ E _).comp
    { toRingHom := dehomogenize E
      commutes' := fun c => by simp [dehomogenize, finSuccEquiv_apply, algebraMap_eq] }

end MaximalLinearCombinations.Weil
