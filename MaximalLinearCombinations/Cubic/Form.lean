module

public import MaximalLinearCombinations.Cubic.Algebra
public import MaximalLinearCombinations.Evaluation
public import MaximalLinearCombinations.Factor
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The cubic forms of the family, as polynomials

For `θ` in a field `K` let `xForm θ = x + θ y + θ² z`.  For three distinct `θ₀, θ₁, θ₂` these are
the coordinates `X₀, X₁, X₂` of the cubic family, and `cubicForm` is the member of the family
with given parameters, written in these coordinates.

The main result `irreducible_cubicForm` says that, under the hypotheses `CubicParams`, this
cubic form is irreducible over `K`.  A reducible cubic form has a linear factor, so it vanishes
on a line; the Vandermonde matrix of the `θᵢ` translates this line into a line in the
coordinates `X₀, X₁, X₂`, which `CubicParams.no_line` excludes.
-/

@[expose] public section

open MvPolynomial Matrix

namespace MaximalLinearCombinations

variable {K : Type*} [Field K]

/-- The linear form `x + θ y + θ² z`. -/
noncomputable def xForm (θ : K) : MvPolynomial (Fin 3) K := X 0 + C θ * X 1 + C (θ ^ 2) * X 2

theorem eval_xForm (p : Fin 3 → K) (θ : K) : eval p (xForm θ) = p 0 + θ * p 1 + θ ^ 2 * p 2 := by
  simp [xForm]

theorem isHomogeneous_xForm (θ : K) : (xForm θ).IsHomogeneous 1 :=
  ((isHomogeneous_X K 0).add (isHomogeneous_C_mul_X θ 1)).add (isHomogeneous_C_mul_X (θ ^ 2) 2)

/-- The cubic form with parameters `a`, `ρ`, `b` in the coordinates `L₀, L₁, L₂`. -/
noncomputable def cubicForm (a r₀ r₁ r₂ b₀ b₁ b₂ : K) (L₀ L₁ L₂ : MvPolynomial (Fin 3) K) :
    MvPolynomial (Fin 3) K :=
  C (a * r₀) * L₀ ^ 2 * L₂ + C (a * r₁) * L₁ ^ 2 * L₀ + C (a * r₂) * L₂ ^ 2 * L₁ +
      C b₀ * L₀ ^ 2 * L₁ + C b₁ * L₁ ^ 2 * L₂ + C b₂ * L₂ ^ 2 * L₀ -
    C ((1 + r₀ * r₁ * r₂) * a + r₂ * b₀ + r₀ * b₁ + r₁ * b₂) * L₀ * L₁ * L₂

theorem eval_cubicForm (p : Fin 3 → K) (a r₀ r₁ r₂ b₀ b₁ b₂ : K)
    (L₀ L₁ L₂ : MvPolynomial (Fin 3) K) :
    eval p (cubicForm a r₀ r₁ r₂ b₀ b₁ b₂ L₀ L₁ L₂) =
      cubicVal a r₀ r₁ r₂ b₀ b₁ b₂ (eval p L₀) (eval p L₁) (eval p L₂) := by
  simp only [cubicForm, cubicVal, map_add, map_sub, map_mul, map_pow, eval_C]

/-- Rotating the parameters and the coordinates together does not change the form. -/
theorem cubicForm_rot (a r₀ r₁ r₂ b₀ b₁ b₂ : K) (L₀ L₁ L₂ : MvPolynomial (Fin 3) K) :
    cubicForm a r₁ r₂ r₀ b₁ b₂ b₀ L₁ L₂ L₀ = cubicForm a r₀ r₁ r₂ b₀ b₁ b₂ L₀ L₁ L₂ := by
  simp only [cubicForm]
  rw [show (1 + r₁ * r₂ * r₀) * a + r₀ * b₁ + r₁ * b₂ + r₂ * b₀ =
    (1 + r₀ * r₁ * r₂) * a + r₂ * b₀ + r₀ * b₁ + r₁ * b₂ by ring]
  ring

theorem cubicForm_add (a a' r₀ r₁ r₂ b₀ b₀' b₁ b₁' b₂ b₂' : K)
    (L₀ L₁ L₂ : MvPolynomial (Fin 3) K) :
    cubicForm (a + a') r₀ r₁ r₂ (b₀ + b₀') (b₁ + b₁') (b₂ + b₂') L₀ L₁ L₂ =
      cubicForm a r₀ r₁ r₂ b₀ b₁ b₂ L₀ L₁ L₂ + cubicForm a' r₀ r₁ r₂ b₀' b₁' b₂' L₀ L₁ L₂ := by
  simp only [cubicForm, C_add, C_mul, C_1]
  ring

theorem cubicForm_mul (c a r₀ r₁ r₂ b₀ b₁ b₂ : K) (L₀ L₁ L₂ : MvPolynomial (Fin 3) K) :
    cubicForm (c * a) r₀ r₁ r₂ (c * b₀) (c * b₁) (c * b₂) L₀ L₁ L₂ =
      C c * cubicForm a r₀ r₁ r₂ b₀ b₁ b₂ L₀ L₁ L₂ := by
  simp only [cubicForm, C_add, C_mul, C_1]
  ring

theorem isHomogeneous_cubicForm (a r₀ r₁ r₂ b₀ b₁ b₂ : K) {L₀ L₁ L₂ : MvPolynomial (Fin 3) K}
    (h₀ : L₀.IsHomogeneous 1) (h₁ : L₁.IsHomogeneous 1) (h₂ : L₂.IsHomogeneous 1) :
    (cubicForm a r₀ r₁ r₂ b₀ b₁ b₂ L₀ L₁ L₂).IsHomogeneous 3 := by
  have hsq : ∀ (c : K) {A B : MvPolynomial (Fin 3) K}, A.IsHomogeneous 1 → B.IsHomogeneous 1 →
      (C c * A ^ 2 * B).IsHomogeneous 3 := fun c A B hA hB => by
    simpa using ((isHomogeneous_C (Fin 3) c).mul (hA.pow 2)).mul hB
  have htri : ∀ c : K, (C c * L₀ * L₁ * L₂).IsHomogeneous 3 := fun c => by
    simpa using (((isHomogeneous_C (Fin 3) c).mul h₀).mul h₁).mul h₂
  exact ((((((hsq _ h₀ h₂).add (hsq _ h₁ h₀)).add (hsq _ h₂ h₁)).add (hsq _ h₀ h₁)).add
    (hsq _ h₁ h₂)).add (hsq _ h₂ h₀)).sub (htri _)

/-- A line in the coordinates `x, y, z` corresponds to a line in the coordinates `X₀, X₁, X₂`:
if the `θᵢ` are distinct and `l ≠ 0`, there is `ℓ ≠ 0` such that every point `x` with
`ℓ · x = 0` is the image of a point `p` with `l · p = 0`. -/
theorem exists_line_transfer {θ₀ θ₁ θ₂ : K} (h₀₁ : θ₀ ≠ θ₁) (h₁₂ : θ₁ ≠ θ₂) (h₀₂ : θ₀ ≠ θ₂)
    {l : Fin 3 → K} (hl : l ≠ 0) :
    ∃ ℓ : Fin 3 → K, ¬(ℓ 0 = 0 ∧ ℓ 1 = 0 ∧ ℓ 2 = 0) ∧
      ∀ x₀ x₁ x₂ : K, ℓ 0 * x₀ + ℓ 1 * x₁ + ℓ 2 * x₂ = 0 →
        ∃ p : Fin 3 → K, eval p (xForm θ₀) = x₀ ∧ eval p (xForm θ₁) = x₁ ∧
          eval p (xForm θ₂) = x₂ ∧ l 0 * p 0 + l 1 * p 1 + l 2 * p 2 = 0 := by
  set V : Matrix (Fin 3) (Fin 3) K := vandermonde ![θ₀, θ₁, θ₂] with hVdef
  have hinj : Function.Injective ![θ₀, θ₁, θ₂] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have hV : IsUnit V.det := isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr hinj)
  refine ⟨l ᵥ* V⁻¹, fun h => hl ?_, fun x₀ x₁ x₂ hx => ?_⟩
  · obtain ⟨e0, e1, e2⟩ := h
    have h0 : l ᵥ* V⁻¹ = 0 := by
      funext i
      fin_cases i <;> assumption
    have h1 : (l ᵥ* V⁻¹) ᵥ* V = l := by rw [vecMul_vecMul, nonsing_inv_mul _ hV, vecMul_one]
    rw [← h1, h0, zero_vecMul]
  · set x : Fin 3 → K := ![x₀, x₁, x₂] with hxdef
    have hVp : V *ᵥ (V⁻¹ *ᵥ x) = x := by rw [mulVec_mulVec, mul_nonsing_inv _ hV, one_mulVec]
    have hlp : l ⬝ᵥ (V⁻¹ *ᵥ x) = 0 := by
      rw [dotProduct_mulVec]
      simpa [dotProduct, Fin.sum_univ_three, hxdef] using hx
    -- the `i`-th coordinate of `V * p` is the value of `xForm θᵢ` at `p`
    have hcoord : ∀ i, eval (V⁻¹ *ᵥ x) (xForm (![θ₀, θ₁, θ₂] i)) = x i := fun i => by
      simpa [mulVec, dotProduct, Fin.sum_univ_three, hVdef, vandermonde_apply, eval_xForm] using
        congrFun hVp i
    exact ⟨V⁻¹ *ᵥ x, hcoord 0, hcoord 1, hcoord 2,
      by simpa [dotProduct, Fin.sum_univ_three] using hlp⟩

/-- **The cubic forms of the family are irreducible.** -/
theorem irreducible_cubicForm {σ : K →+* K} {a r₀ r₁ r₂ b₀ b₁ b₂ : K}
    (P : CubicParams σ a r₀ r₁ r₂ b₀ b₁ b₂) {θ₀ θ₁ θ₂ : K} (h₀₁ : θ₀ ≠ θ₁) (h₁₂ : θ₁ ≠ θ₂)
    (h₀₂ : θ₀ ≠ θ₂) :
    Irreducible (cubicForm a r₀ r₁ r₂ b₀ b₁ b₂ (xForm θ₀) (xForm θ₁) (xForm θ₂)) := by
  set G := cubicForm a r₀ r₁ r₂ b₀ b₁ b₂ (xForm θ₀) (xForm θ₁) (xForm θ₂) with hG
  have hGh : G.IsHomogeneous 3 :=
    isHomogeneous_cubicForm _ _ _ _ _ _ _ (isHomogeneous_xForm θ₀) (isHomogeneous_xForm θ₁)
      (isHomogeneous_xForm θ₂)
  -- no linear form divides `G`
  have key : ∀ L : MvPolynomial (Fin 3) K, L.IsHomogeneous 1 → L ≠ 0 → ¬L ∣ G := by
    intro L hL hL0 hLG
    set l : Fin 3 → K := fun i => L.coeff (Finsupp.single i 1) with hl
    have hLeval : ∀ p : Fin 3 → K, eval p L = l 0 * p 0 + l 1 * p 1 + l 2 * p 2 := by
      intro p
      conv_lhs => rw [eq_sum_C_mul_X_of_isHomogeneous_one hL]
      simp [Fin.sum_univ_three, hl]
    have hl0 : l ≠ 0 := by
      intro h
      apply hL0
      rw [eq_sum_C_mul_X_of_isHomogeneous_one hL]
      simp [show ∀ i, L.coeff (Finsupp.single i 1) = 0 from congrFun h]
    obtain ⟨ℓ, hℓ, hline⟩ := exists_line_transfer h₀₁ h₁₂ h₀₂ hl0
    refine P.no_line hℓ fun x₀ x₁ x₂ hx => ?_
    obtain ⟨p, hp0, hp1, hp2, hpl⟩ := hline x₀ x₁ x₂ hx
    obtain ⟨Q, hQ⟩ := hLG
    have hGp : eval p G = 0 := by rw [hQ, map_mul, hLeval, hpl, zero_mul]
    rwa [hG, eval_cubicForm, hp0, hp1, hp2] at hGp
  have hG0 : G ≠ 0 := by
    intro h0
    exact key (X 0) (isHomogeneous_X K 0) (X_ne_zero 0) (h0 ▸ dvd_zero _)
  by_contra hirr
  obtain ⟨L, hL, hL0, hLG⟩ := exists_linear_dvd_of_not_irreducible hGh hG0 hirr
  exact key L hL hL0 hLG

end MaximalLinearCombinations
