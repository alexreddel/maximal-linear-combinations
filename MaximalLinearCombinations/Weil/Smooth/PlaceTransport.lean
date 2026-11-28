module

public import MaximalLinearCombinations.Weil.Smooth.Degree
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Transporting places along algebra equivalences

An algebra equivalence transports the normalized valuation and induces linear
equivalences on the valuation ring and the residue space. In particular,
automorphisms of a field over its constants act on places and preserve their degrees.
-/

@[expose] public section

namespace MaximalLinearCombinations.Weil.Place

variable {E K L M : Type*} [Field E] [Field K] [Field L] [Field M]
    [Algebra E K] [Algebra E L] [Algebra E M]

/-- The place on the target field obtained by applying the valuation to the inverse image. -/
def mapAlgEquiv (P : Place E K) (e : K ≃ₐ[E] L) : Place E L where
  v := P.v.comap e.symm.toRingHom
  surjective := P.surjective.comp e.symm.surjective
  trivial_on c hc := by
    change P.v (e.symm (algebraMap E L c)) = 1
    rw [e.symm.commutes]
    exact P.trivial_on c hc

@[simp]
theorem mapAlgEquiv_refl (P : Place E K) : P.mapAlgEquiv (AlgEquiv.refl : K ≃ₐ[E] K) = P := by
  ext x
  rfl

@[simp]
theorem mapAlgEquiv_trans (P : Place E K) (e : K ≃ₐ[E] L) (f : L ≃ₐ[E] M) :
    (P.mapAlgEquiv e).mapAlgEquiv f = P.mapAlgEquiv (e.trans f) := by
  ext x
  rfl

/-- The induced bijection on places. -/
def equivMapAlgEquiv (e : K ≃ₐ[E] L) : Place E K ≃ Place E L where
  toFun P := P.mapAlgEquiv e
  invFun P := P.mapAlgEquiv e.symm
  left_inv P := by simp
  right_inv P := by simp

/-- The equivalence of valuation rings induced by an algebra equivalence. -/
def valuationRingEquivMapAlgEquiv (P : Place E K) (e : K ≃ₐ[E] L) :
    P.valuationRing ≃ₗ[E] (P.mapAlgEquiv e).valuationRing :=
  e.toLinearEquiv.ofSubmodules _ _ (by
    ext x
    rw [Submodule.mem_map_equiv]
    rfl)

/-- The equivalence of residue spaces induced by an algebra equivalence. -/
def residueEquivMapAlgEquiv (P : Place E K) (e : K ≃ₐ[E] L) :
    P.Residue ≃ₗ[E] (P.mapAlgEquiv e).Residue :=
  Submodule.Quotient.equiv _ _ (P.valuationRingEquivMapAlgEquiv e) (by
    ext x
    rw [Submodule.mem_map_equiv]
    rfl)

@[simp]
theorem deg_mapAlgEquiv (P : Place E K) (e : K ≃ₐ[E] L) :
    (P.mapAlgEquiv e).deg = P.deg :=
  (P.residueEquivMapAlgEquiv e).finrank_eq.symm

instance : MulAction (K ≃ₐ[E] K) (Place E K) where
  smul e P := P.mapAlgEquiv e
  one_smul P := P.mapAlgEquiv_refl
  mul_smul e f P := (P.mapAlgEquiv_trans f e).symm

/-- The left action uses the inverse automorphism on the argument of the valuation. -/
@[simp]
theorem v_smul (e : K ≃ₐ[E] K) (P : Place E K) (x : K) :
    (e • P).v x = P.v (e.symm x) := rfl

@[simp]
theorem deg_smul (e : K ≃ₐ[E] K) (P : Place E K) :
    (e • P).deg = P.deg :=
  P.deg_mapAlgEquiv e

end MaximalLinearCombinations.Weil.Place
