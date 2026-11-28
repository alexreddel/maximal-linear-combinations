module

public import MaximalLinearCombinations.Cubic.Form
public import MaximalLinearCombinations.Cubic.Parameter
public import MaximalLinearCombinations.Cubic.Roots
public import MaximalLinearCombinations.Descent
public import MaximalLinearCombinations.Extension
public import MaximalLinearCombinations.Statement

/-!
# The cubic family over a finite field with more than two elements

Over a finite field `k` with more than two elements there is a four-dimensional good space of
cubics.

Take `τ ≠ -3` such that `U³ + τ U + 1` has no root in `k` (`exists_cubic_no_root`), its roots
`θ₀, θ₁, θ₂` in the algebraic closure, and a cubic extension `E` of `k`.  For `a` in `k` and `b`
in `E`, the cubic form with parameters `a` and the conjugates of `b`, written in the coordinates
`Xᵢ = x + θᵢ y + θᵢ² z`, is fixed by Frobenius, so it has coefficients in `k`.  These forms make
up a space of dimension `1 + 3 = 4`, and each nonzero one is irreducible over the algebraic
closure by `irreducible_cubicForm`.
-/

@[expose] public section

open MvPolynomial

namespace MaximalLinearCombinations

section

variable {k : Type*} [Field k] {K : Type*} [Field K] [Algebra k K]

theorem polyConj_xForm (τ : K ≃ₐ[k] K) (θ : K) : polyConj τ (xForm θ) = xForm (τ θ) := by
  simp only [xForm, map_add, map_mul, polyConj_C, polyConj_X, map_pow]

theorem polyConj_cubicForm (τ : K ≃ₐ[k] K) (a r₀ r₁ r₂ b₀ b₁ b₂ : K)
    (L₀ L₁ L₂ : MvPolynomial (Fin 3) K) :
    polyConj τ (cubicForm a r₀ r₁ r₂ b₀ b₁ b₂ L₀ L₁ L₂) =
      cubicForm (τ a) (τ r₀) (τ r₁) (τ r₂) (τ b₀) (τ b₁) (τ b₂) (polyConj τ L₀) (polyConj τ L₁)
        (polyConj τ L₂) := by
  simp only [cubicForm, map_add, map_sub, map_mul, map_pow, polyConj_C, map_one]

end

variable {k : Type*} [Field k] [Finite k] {K : Type*} [Field K] [Algebra k K]
  [Algebra.IsAlgebraic k K]

variable (k K) in
/-- The member of the cubic family with parameters `a` in `k` and `b` in `K`. -/
noncomputable def cubicMember (θ₀ θ₁ θ₂ : K) (a : k) (b : K) : MvPolynomial (Fin 3) K :=
  cubicForm (algebraMap k K a) (1 - θ₀)⁻¹ (1 - θ₁)⁻¹ (1 - θ₂)⁻¹ b (frob k K b)
    (frob k K (frob k K b)) (xForm θ₀) (xForm θ₁) (xForm θ₂)

/-- A member of the cubic family whose parameter `b` lies in the cubic extension is fixed by
Frobenius, so it has coefficients in `k`. -/
theorem exists_map_eq_cubicMember {τ : k} {θ₀ θ₁ θ₂ : K} (R : CubicRoots k K τ θ₀ θ₁ θ₂) (a : k)
    {b : K} (hb : frob k K (frob k K (frob k K b)) = b) :
    ∃ F : MvPolynomial (Fin 3) k, map (algebraMap k K) F = cubicMember k K θ₀ θ₁ θ₂ a b := by
  apply exists_map_eq_of_polyConj_frob_eq
  rw [cubicMember, polyConj_cubicForm, polyConj_xForm, polyConj_xForm, polyConj_xForm, R.σ₀,
    R.σ₁, R.σ₂, map_inv₀, map_inv₀, map_inv₀, map_sub, map_sub, map_sub, map_one, R.σ₀, R.σ₁,
    R.σ₂, hb, (frob k K).commutes, cubicForm_rot]

/-- A member of the cubic family with nonzero parameters is irreducible. -/
theorem irreducible_cubicMember {τ : k} {θ₀ θ₁ θ₂ : K} (R : CubicRoots k K τ θ₀ θ₁ θ₂)
    (hτ : τ ≠ -3) (hroot : ∀ u : k, u ^ 3 + τ * u + 1 ≠ 0) (a : k) {b : K}
    (hb : frob k K (frob k K (frob k K b)) = b) (hab : a ≠ 0 ∨ b ≠ 0) :
    Irreducible (cubicMember k K θ₀ θ₁ θ₂ a b) :=
  irreducible_cubicForm (R.params hτ hroot a hb hab) R.ne₀₁ R.ne₁₂ R.ne₀₂

/-- **The cubic family.** Over a finite field with more than two elements there is a
good space of cubics of dimension four. -/
theorem exists_isGoodSpace_three (k : Type*) [Field k] [Finite k] (hq : 2 < Nat.card k) :
    ∃ W : Submodule k (MvPolynomial (Fin 3) k), IsGoodSpace 3 W ∧ Module.finrank k W = 4 := by
  obtain ⟨τ, hτ, hroot⟩ := exists_cubic_no_root k hq
  obtain ⟨θ₀, θ₁, θ₂, R⟩ := exists_cubicRoots (K := AlgebraicClosure k) hroot
  obtain ⟨E, _, _, _, -, hE, -⟩ := exists_extension_of_finrank k 3 (by norm_num)
  let f : E →ₐ[k] AlgebraicClosure k := IsAlgClosed.lift
  have hf : ∀ b : E, frob k _ (frob k _ (frob k _ (f b))) = f b := fun b => by
    have h := frob_pow_finrank_apply k f b
    rwa [hE, pow_succ, pow_succ, pow_one, AlgEquiv.mul_apply, AlgEquiv.mul_apply] at h
  -- the family as a linear map
  let Ψ : k × E →ₗ[k] MvPolynomial (Fin 3) (AlgebraicClosure k) :=
    { toFun := fun x => cubicMember k (AlgebraicClosure k) θ₀ θ₁ θ₂ x.1 (f x.2)
      map_add' := fun x y => by
        simp only [cubicMember, Prod.fst_add, Prod.snd_add, map_add, cubicForm_add]
      map_smul' := fun c x => by
        have h1 : (c • x).1 = c * x.1 := rfl
        have h2 : f (c • x).2 = algebraMap k (AlgebraicClosure k) c * f x.2 := by
          rw [Prod.smul_snd, map_smul, Algebra.smul_def]
        simp only [cubicMember, h1, h2, map_mul, AlgEquiv.commutes, cubicForm_mul,
          RingHom.id_apply]
        rw [Algebra.smul_def, MvPolynomial.algebraMap_apply] }
  have hΨ : ∀ x : k × E, x ≠ 0 → Irreducible (Ψ x) := by
    intro x hx
    refine irreducible_cubicMember R hτ hroot x.1 (hf x.2) ?_
    by_contra hcon
    push Not at hcon
    exact hx (Prod.ext hcon.1 ((map_eq_zero f).mp hcon.2))
  have hΨinj : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    by_contra hx0
    exact (hΨ x hx0).ne_zero hx
  -- base change of polynomials, as a linear map
  let ι : MvPolynomial (Fin 3) k →ₗ[k] MvPolynomial (Fin 3) (AlgebraicClosure k) :=
    (mapAlgHom (Algebra.ofId k (AlgebraicClosure k))).toLinearMap
  have hι : ∀ F, ι F = map (algebraMap k (AlgebraicClosure k)) F := fun F => rfl
  have hιinj : Function.Injective ι := map_injective _ (algebraMap k (AlgebraicClosure k)).injective
  have hle : LinearMap.range Ψ ≤ LinearMap.range ι := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨F, hF⟩ := exists_map_eq_cubicMember R x.1 (hf x.2)
    exact ⟨F, hF⟩
  refine ⟨(LinearMap.range Ψ).comap ι, ⟨fun F hF => ?_, fun F hF hF0 => ?_⟩, ?_⟩
  · obtain ⟨x, hx⟩ := hF
    refine IsHomogeneous.of_map (algebraMap k (AlgebraicClosure k)).injective ?_
    rw [← hι, ← hx]
    exact isHomogeneous_cubicForm _ _ _ _ _ _ _ (isHomogeneous_xForm θ₀) (isHomogeneous_xForm θ₁)
      (isHomogeneous_xForm θ₂)
  · obtain ⟨x, hx⟩ := hF
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [map_zero] at hx
      exact hF0 (hιinj (by rw [← hx, map_zero]))
    rw [GeomIrreducible, ← hι, ← hx]
    exact hΨ x hx0
  · have h1 : Module.finrank k ((LinearMap.range Ψ).comap ι) =
        Module.finrank k (((LinearMap.range Ψ).comap ι).map ι) :=
      (Submodule.equivMapOfInjective ι hιinj _).finrank_eq
    rw [h1, Submodule.map_comap_eq, inf_eq_right.mpr hle, LinearMap.finrank_range_of_inj hΨinj,
      Module.finrank_prod, Module.finrank_self, hE]

end MaximalLinearCombinations
