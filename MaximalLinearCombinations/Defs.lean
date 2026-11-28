module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.Nilpotent
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Geometric irreducibility and good spaces of forms

The basic definitions of the project.

* `GeomIrreducible F`: the polynomial `F` in three variables over a field `k` is irreducible over
  the algebraic closure of `k`.
* `IsGoodSpace d W`: `W` is a `k`-space of homogeneous polynomials of degree `d` in three
  variables, all of whose nonzero members are geometrically irreducible.

Irreducibility is polynomial irreducibility, so a form with a repeated factor is not irreducible.
-/

@[expose] public section

open MvPolynomial

namespace MaximalLinearCombinations

variable {k : Type*} [Field k]

/-- A polynomial over a field is a unit as soon as its image over a larger field is a unit. -/
theorem isUnit_of_isUnit_map {σ K : Type*} [Field K] (f : k →+* K) {F : MvPolynomial σ k}
    (h : IsUnit (map f F)) : IsUnit F := by
  rw [MvPolynomial.isUnit_iff] at h ⊢
  simp only [coeff_map] at h
  refine ⟨isUnit_iff_ne_zero.mpr fun h0 => ?_, fun i hi => ?_⟩
  · simp [h0] at h
  · have h0 : F.coeff i = 0 := (map_eq_zero f).mp (h.2 i hi).eq_zero
    simp [h0]

/-- A polynomial over a field is irreducible as soon as its image over a larger field is. -/
theorem irreducible_of_irreducible_map {σ K : Type*} [Field K] (f : k →+* K)
    {F : MvPolynomial σ k} (h : Irreducible (map f F)) : Irreducible F :=
  haveI : IsLocalHom (map (σ := σ) f) := ⟨fun _ ha => isUnit_of_isUnit_map f ha⟩
  Irreducible.of_map (f := map (σ := σ) f) h

/-- A polynomial in three variables over `k` is *geometrically irreducible* if it is irreducible
over the algebraic closure of `k`. -/
def GeomIrreducible (F : MvPolynomial (Fin 3) k) : Prop :=
  Irreducible (map (algebraMap k (AlgebraicClosure k)) F)

/-- A geometrically irreducible polynomial is irreducible over the base field. -/
theorem GeomIrreducible.irreducible {F : MvPolynomial (Fin 3) k} (h : GeomIrreducible F) :
    Irreducible F :=
  irreducible_of_irreducible_map _ h

theorem GeomIrreducible.ne_zero {F : MvPolynomial (Fin 3) k} (h : GeomIrreducible F) : F ≠ 0 :=
  h.irreducible.ne_zero

/-- Geometric irreducibility can be tested over any algebraic closure of `k`, not only the
specific model `AlgebraicClosure k`. -/
theorem geomIrreducible_iff_of_isAlgClosure (K : Type*) [Field K] [Algebra k K]
    [IsAlgClosure k K] (F : MvPolynomial (Fin 3) k) :
    GeomIrreducible F ↔ Irreducible (map (algebraMap k K) F) := by
  let e : AlgebraicClosure k ≃ₐ[k] K := IsAlgClosure.equiv k _ _
  have hc : ((e : AlgebraicClosure k ≃+* K) : AlgebraicClosure k →+* K).comp
      (algebraMap k (AlgebraicClosure k)) = algebraMap k K := by
    ext x
    simp
  rw [GeomIrreducible, ← hc, ← map_map, ← mapEquiv_apply, MulEquiv.irreducible_iff]

/-- A *good space* of degree `d`: a `k`-space of homogeneous polynomials of degree `d` in three
variables, all of whose nonzero members are geometrically irreducible. -/
def IsGoodSpace (d : ℕ) (W : Submodule k (MvPolynomial (Fin 3) k)) : Prop :=
  W ≤ homogeneousSubmodule (Fin 3) k d ∧ ∀ F ∈ W, F ≠ 0 → GeomIrreducible F

theorem IsGoodSpace.isHomogeneous {d : ℕ} {W : Submodule k (MvPolynomial (Fin 3) k)}
    (h : IsGoodSpace d W) {F : MvPolynomial (Fin 3) k} (hF : F ∈ W) : F.IsHomogeneous d :=
  h.1 hF

theorem IsGoodSpace.geomIrreducible {d : ℕ} {W : Submodule k (MvPolynomial (Fin 3) k)}
    (h : IsGoodSpace d W) {F : MvPolynomial (Fin 3) k} (hF : F ∈ W) (hF0 : F ≠ 0) :
    GeomIrreducible F :=
  h.2 F hF hF0

end MaximalLinearCombinations
