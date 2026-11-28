module

public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Data.Sym.Card
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# The dimension of the space of forms of a given degree

The space of homogeneous polynomials of degree `d` in the variables `σ` over a field `k` has a
basis of monomials, so its dimension is the number of monomials of degree `d`, namely
`(Fintype.card σ).multichoose d`.  In two variables this is `d + 1`, and in three variables it is
`(d + 2).choose 2`.
-/

@[expose] public section

open MvPolynomial

namespace MaximalLinearCombinations

variable (σ : Type*) (k : Type*) [Field k] (d : ℕ)

open scoped Classical in
/-- Exponent vectors of degree `d` correspond to multisets of `d` variables. -/
noncomputable def degreeEquivSym : {m : σ →₀ ℕ | m.degree = d} ≃ Sym σ d :=
  ((Sym.equivNatSum σ d).trans
    (Equiv.subtypeEquivRight fun m => by simp [Finsupp.degree_apply, Finsupp.sum])).symm

/-- The space of forms of degree `d` is the space of finitely supported functions on the set of
monomials of degree `d`. -/
noncomputable def homogeneousSubmoduleEquiv :
    homogeneousSubmodule σ k d ≃ₗ[k] ({m : σ →₀ ℕ | m.degree = d} →₀ k) :=
  LinearEquiv.ofEq _ _ (homogeneousSubmodule_eq_finsupp_supported σ k d) ≪≫ₗ
    AddMonoidAlgebra.supportedEquivFinsupp _

instance [Finite σ] : Module.Finite k (homogeneousSubmodule σ k d) := by
  classical
  have : Finite {m : σ →₀ ℕ | m.degree = d} := by
    have := Fintype.ofFinite σ
    exact Finite.of_equiv _ (degreeEquivSym σ d).symm
  exact Module.Finite.equiv (homogeneousSubmoduleEquiv σ k d).symm

/-- The dimension of the space of forms of degree `d` in the variables `σ`. -/
theorem finrank_homogeneousSubmodule [Fintype σ] :
    Module.finrank k (homogeneousSubmodule σ k d) = (Fintype.card σ).multichoose d := by
  classical
  have : Fintype {m : σ →₀ ℕ | m.degree = d} := Fintype.ofEquiv _ (degreeEquivSym σ d).symm
  rw [(homogeneousSubmoduleEquiv σ k d).finrank_eq, Module.finrank_finsupp_self,
    Fintype.card_congr (degreeEquivSym σ d), Sym.card_sym_eq_multichoose]

/-- Binary forms of degree `d` form a space of dimension `d + 1`. -/
theorem finrank_homogeneousSubmodule_fin_two :
    Module.finrank k (homogeneousSubmodule (Fin 2) k d) = d + 1 := by
  rw [finrank_homogeneousSubmodule, Fintype.card_fin, Nat.multichoose_two]

/-- Ternary forms of degree `d` form a space of dimension `(d + 2).choose 2`. -/
theorem finrank_homogeneousSubmodule_fin_three :
    Module.finrank k (homogeneousSubmodule (Fin 3) k d) = (d + 2).choose 2 := by
  rw [finrank_homogeneousSubmodule, Fintype.card_fin, Nat.multichoose_eq,
    show 3 + d - 1 = d + 2 by omega, Nat.choose_symm_add]

end MaximalLinearCombinations
