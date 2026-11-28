module

public import MaximalLinearCombinations.Descent
public import MaximalLinearCombinations.Evaluation
public import MaximalLinearCombinations.Extension
public import MaximalLinearCombinations.Factor
public import MaximalLinearCombinations.UpperBound

/-!
# Degree two

The degree-two case of the main theorem: over a finite field `k`, the largest good space of
conics has dimension three.

Take `α` of degree three over `k` and the point `P = (1, α, α²)`.  The conics over `k` through
`P` form a space of dimension at least `6 - 3 = 3`.  If such a conic were reducible over the
algebraic closure, it would have a line through `P` as a factor.  That line has at most two
conjugates, while `P` has three, so the line passes through every conjugate of `P`, and descent
then gives a line over `k` through `P`.  This contradicts the independence of `1, α, α²`.
-/

@[expose] public section

open MvPolynomial

namespace MaximalLinearCombinations

variable {k : Type*} [Field k] [Finite k]

/-- A nonzero conic over `k` through a point whose three coordinates lie in a cubic extension of
`k` and are linearly independent over `k` is geometrically irreducible. -/
theorem geomIrreducible_of_conic_through {E : Type*} [Field E] [Algebra k E]
    [FiniteDimensional k E] (hE : Module.finrank k E = 3) {P : Fin 3 → E}
    (hP : LinearIndependent k P) {F : MvPolynomial (Fin 3) k} (hF : F.IsHomogeneous 2)
    (hF0 : F ≠ 0) (hFP : aeval P F = 0) : GeomIrreducible F := by
  by_contra hirr
  let f : E →ₐ[k] AlgebraicClosure k := IsAlgClosed.lift
  have hFP' : aeval (fun i => f (P i)) F = 0 := by
    rw [← comp_aeval_apply, hFP, map_zero]
  obtain ⟨G, hG, hGF, hGP, hGd⟩ :=
    exists_irreducible_factor_of_not_geomIrreducible hF hF0 (by norm_num) hirr hFP'
  have hG1 : G.totalDegree = 1 := by
    have := totalDegree_pos_of_irreducible hG
    omega
  obtain ⟨G', hG'0, hG'h, hG'P⟩ := exists_rational_form_of_irreducible_factor hF hF0 hG hGF
    (n := 3) (fun i => hE ▸ frob_pow_finrank_apply k f (P i)) (fun r hr0 hr => by
      rw [hG1, mul_one] at hr
      obtain rfl | rfl : r = 1 ∨ r = 2 := by omega
      all_goals decide) hGP
  rw [hG1] at hG'h
  have h0 : f (aeval P G') = 0 := by
    rw [comp_aeval_apply]
    exact hG'P
  exact hG'0 (eq_zero_of_isHomogeneous_one_of_aeval_eq_zero hP hG'h ((map_eq_zero f).mp h0))

/-- **The main theorem in degree two**: over a finite field, the largest dimension of a
good space of conics is three. -/
theorem mainStatement_two (k : Type*) [Field k] [Finite k] : MainStatement k 2 := by
  obtain ⟨E, _, _, _, α, hE, hα⟩ := exists_extension_of_finrank k 3 (by norm_num)
  let P : Fin 3 → E := fun i => α ^ (i : ℕ)
  let φ : MvPolynomial (Fin 3) k →ₗ[k] E := (aeval P : MvPolynomial (Fin 3) k →ₐ[k] E).toLinearMap
  let W : Submodule k (MvPolynomial (Fin 3) k) :=
    homogeneousSubmodule (Fin 3) k 2 ⊓ LinearMap.ker φ
  have hW : IsGoodSpace 2 W :=
    ⟨inf_le_left, fun F hF hF0 => geomIrreducible_of_conic_through hE hα hF.1 hF0 hF.2⟩
  refine mainStatement_iff.mpr ⟨⟨W, hW, ?_⟩, fun W' hW' => hW'.finrank_le_maxDim (by norm_num)⟩
  have h1 : (2 + 2).choose 2 ≤ Module.finrank k W + Module.finrank k E :=
    finrank_homogeneousSubmodule_inf_ker_ge 2 φ
  have h2 : Module.finrank k W ≤ 2 + 1 := hW.finrank_le le_rfl
  have h3 : (2 + 2).choose 2 = 6 := by decide
  rw [maxDim_of_two_le le_rfl]
  omega

end MaximalLinearCombinations
