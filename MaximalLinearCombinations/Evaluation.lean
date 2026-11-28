module

public import MaximalLinearCombinations.Forms
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Forms vanishing under a linear map, and linear forms

* `finrank_homogeneousSubmodule_inf_ker_ge`: the forms of degree `d` in three variables that are
  killed by a linear map to a space `U` form a space of dimension at least
  `(d + 2).choose 2 - dim U`.  With the map "evaluate at a point with coordinates in an extension
  field" this is the dimension count behind every construction.
* `eq_zero_of_isHomogeneous_one_of_aeval_eq_zero`: a linear form that vanishes at a point with
  linearly independent coordinates is zero.
-/

@[expose] public section

open MvPolynomial

namespace MaximalLinearCombinations

variable {k : Type*} [Field k]

/-- The forms of degree `d` in the kernel of a linear map to `U` form a space of dimension at
least `(d + 2).choose 2 - dim U`. -/
theorem finrank_homogeneousSubmodule_inf_ker_ge {U : Type*} [AddCommGroup U] [Module k U]
    [Module.Finite k U] (d : ℕ) (φ : MvPolynomial (Fin 3) k →ₗ[k] U) :
    (d + 2).choose 2 ≤
      Module.finrank k ↥(homogeneousSubmodule (Fin 3) k d ⊓ LinearMap.ker φ) +
        Module.finrank k U := by
  let f : homogeneousSubmodule (Fin 3) k d →ₗ[k] U :=
    φ.domRestrict (homogeneousSubmodule (Fin 3) k d)
  have h1 := f.finrank_range_add_finrank_ker
  have h2 : Module.finrank k (LinearMap.range f) ≤ Module.finrank k U := Submodule.finrank_le _
  have h3 : Module.finrank k (LinearMap.ker f) =
      Module.finrank k ↥(homogeneousSubmodule (Fin 3) k d ⊓ LinearMap.ker φ) := by
    have hmap : (LinearMap.ker f).map (homogeneousSubmodule (Fin 3) k d).subtype =
        homogeneousSubmodule (Fin 3) k d ⊓ LinearMap.ker φ := by
      rw [LinearMap.ker_domRestrict, Submodule.map_comap_subtype]
    rw [← hmap]
    exact (Submodule.equivMapOfInjective _ (Submodule.injective_subtype _) _).finrank_eq
  rw [finrank_homogeneousSubmodule_fin_three] at h1
  omega

variable {ι : Type*}

/-- A linear form is the sum of its coefficients times the variables. -/
theorem eq_sum_C_mul_X_of_isHomogeneous_one [Fintype ι] {R : Type*} [CommSemiring R]
    {G : MvPolynomial ι R} (hG : G.IsHomogeneous 1) :
    G = ∑ i, C (G.coeff (Finsupp.single i 1)) * X i := by
  classical
  ext m
  rw [coeff_sum]
  simp only [coeff_C_mul, coeff_X, mul_ite, mul_one, mul_zero]
  by_cases hm : m.degree = 1
  · obtain ⟨a, rfl⟩ := (Finsupp.sum_eq_one_iff m).mp hm
    simp [Finsupp.single_left_inj (one_ne_zero (α := ℕ))]
  · have hne : ∀ i, Finsupp.single i 1 ≠ m := by
      rintro i rfl
      exact hm (Finsupp.degree_single i 1)
    simp [hG.coeff_eq_zero hm, hne]

/-- The value of a linear form at a point. -/
theorem aeval_of_isHomogeneous_one [Fintype ι] {R A : Type*} [CommSemiring R] [CommSemiring A]
    [Algebra R A] (P : ι → A) {G : MvPolynomial ι R} (hG : G.IsHomogeneous 1) :
    aeval P G = ∑ i, G.coeff (Finsupp.single i 1) • P i := by
  conv_lhs => rw [eq_sum_C_mul_X_of_isHomogeneous_one hG]
  simp only [map_sum, map_mul, aeval_C, aeval_X, Algebra.smul_def]

/-- A linear form over `k` that vanishes at a point whose coordinates are linearly independent
over `k` is zero. -/
theorem eq_zero_of_isHomogeneous_one_of_aeval_eq_zero [Finite ι] {E : Type*} [CommRing E]
    [Algebra k E] {P : ι → E} (hP : LinearIndependent k P) {G : MvPolynomial ι k}
    (hG : G.IsHomogeneous 1) (h : aeval P G = 0) : G = 0 := by
  have := Fintype.ofFinite ι
  rw [aeval_of_isHomogeneous_one P hG] at h
  have hc := Fintype.linearIndependent_iff.mp hP _ h
  rw [eq_sum_C_mul_X_of_isHomogeneous_one hG]
  simp [hc]

end MaximalLinearCombinations
