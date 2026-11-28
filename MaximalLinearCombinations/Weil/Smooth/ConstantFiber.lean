module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition

/-!
# Degree-one primes in a constant extension fiber

The degree-one primes above a maximal ideal correspond to embeddings of its
residue field into the enlarged constants. For finite fields, the number of
these embeddings is the residue degree when it divides the extension degree.
-/

public section

open scoped TensorProduct
open Algebra.TensorProduct

namespace MaximalLinearCombinations.Weil

private theorem algHom_self_surjective {F B : Type*} [Field F] [CommRing B] [Algebra F B]
    (f : B →ₐ[F] F) : Function.Surjective f :=
  fun a => ⟨algebraMap F B a, f.commutes a⟩

private theorem finrank_quotientKer_eq_one {F B : Type*} [Field F] [CommRing B] [Algebra F B]
    (f : B →ₐ[F] F) : Module.finrank F (B ⧸ RingHom.ker f) = 1 := by
  let e := Ideal.quotientKerAlgEquivOfSurjective (algHom_self_surjective f)
  exact e.toLinearEquiv.finrank_eq.trans (Module.finrank_self F)

/-- A maximal ideal whose quotient has dimension one over the base field. -/
abbrev DegreeOneMaximalIdeal (F B : Type*) [Field F] [CommRing B] [Algebra F B] :=
  {q : Ideal B // q.IsMaximal ∧ Module.finrank F (B ⧸ q) = 1}

private noncomputable def quotientEquivOfDegreeOne {F B : Type*}
    [Field F] [CommRing B] [Algebra F B] (q : DegreeOneMaximalIdeal F B) :
    (B ⧸ q.val) ≃ₐ[F] F :=
  (AlgEquiv.ofBijective (Algebra.ofId F (B ⧸ q.val))
    (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp q.property.2)).symm

/-- Taking the kernel identifies rational algebra maps with degree-one maximal ideals. -/
noncomputable def algHomEquivDegreeOneMaximalIdeal {F B : Type*}
    [Field F] [CommRing B] [Algebra F B] : (B →ₐ[F] F) ≃ DegreeOneMaximalIdeal F B where
  toFun f := ⟨RingHom.ker f, RingHom.ker_isMaximal_of_surjective f (algHom_self_surjective f),
    finrank_quotientKer_eq_one f⟩
  invFun q := (quotientEquivOfDegreeOne q).toAlgHom.comp (Ideal.Quotient.mkₐ F q.val)
  left_inv f := by
    let e := quotientEquivOfDegreeOne (F := F) (B := B) ⟨RingHom.ker f,
      RingHom.ker_isMaximal_of_surjective f (algHom_self_surjective f),
      finrank_quotientKer_eq_one f⟩
    ext x
    change e (Ideal.Quotient.mk _ x) = f x
    apply e.symm.injective
    rw [AlgEquiv.symm_apply_apply]
    change Ideal.Quotient.mk (RingHom.ker f) x = e.symm (algebraMap F F (f x))
    rw [e.symm.commutes, IsScalarTower.algebraMap_apply F B]
    apply Ideal.Quotient.eq.mpr
    exact RingHom.mem_ker.mpr (by simp)
  right_inv q := by
    apply Subtype.ext
    exact (RingHom.ker_comp_of_injective
      (f := (quotientEquivOfDegreeOne q).toRingEquiv.toRingHom)
      (Ideal.Quotient.mkₐ F q.val).toRingHom (quotientEquivOfDegreeOne q).injective).trans
      (Ideal.Quotient.mkₐ_ker F _)

@[simp]
theorem algHomEquivDegreeOneMaximalIdeal_val {F B : Type*}
    [Field F] [CommRing B] [Algebra F B] (f : B →ₐ[F] F) :
    (algHomEquivDegreeOneMaximalIdeal f).val = RingHom.ker f := by
  unfold algHomEquivDegreeOneMaximalIdeal
  rfl

section Fiber

variable {E E' A : Type*} [Field E] [Field E'] [CommRing A] [Algebra E E'] [Algebra E A]

/-- A degree-one prime of the algebra after extending constants, lying above `m`. -/
abbrev ConstantFiberPrime (E' : Type*) [Field E'] [Algebra E E'] (m : Ideal A) :=
  {q : Ideal (E' ⊗[E] A) // (q.IsMaximal ∧ Module.finrank E' ((E' ⊗[E] A) ⧸ q) = 1) ∧
    q.comap (includeRight (R := E) (A := E')).toRingHom = m}

private noncomputable def kerEqEquivQuotientAlgHom (m : Ideal A) [m.IsMaximal] :
    {f : A →ₐ[E] E' // RingHom.ker f = m} ≃ ((A ⧸ m) →ₐ[E] E') where
  toFun f := Ideal.Quotient.liftₐ m f.val fun a ha => RingHom.mem_ker.mp (f.property.symm ▸ ha)
  invFun g := ⟨g.comp (Ideal.Quotient.mkₐ E m), by
    let : Field (A ⧸ m) := Ideal.Quotient.field m
    exact (RingHom.ker_comp_of_injective (Ideal.Quotient.mkₐ E m).toRingHom g.injective).trans
      (Ideal.Quotient.mkₐ_ker E _)⟩
  left_inv f := by
    apply Subtype.ext
    ext a
    rfl
  right_inv g := by
    ext a
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    rfl

/-- The rational points of the base change above `m` correspond to algebra maps from `A/m`. -/
noncomputable def constantFiberAlgHomEquiv (m : Ideal A) [m.IsMaximal] :
    {f : (E' ⊗[E] A) →ₐ[E'] E' //
      (RingHom.ker f).comap (includeRight (R := E) (A := E')).toRingHom = m} ≃
    ((A ⧸ m) →ₐ[E] E') :=
  (Equiv.subtypeEquiv (AlgHom.liftEquiv E E' A E').symm fun _ => Iff.rfl).trans
    (kerEqEquivQuotientAlgHom m)

/-- Taking the kernel of the map from the tensor algebra identifies residue embeddings
with the degree-one primes in the fiber. -/
noncomputable def residueAlgHomEquivConstantFiberPrime (m : Ideal A) [m.IsMaximal] :
    ((A ⧸ m) →ₐ[E] E') ≃ ConstantFiberPrime (E := E) E' m := by
  let i := (includeRight (R := E) (A := E') (B := A)).toRingHom
  let e := algHomEquivDegreeOneMaximalIdeal (F := E') (B := E' ⊗[E] A)
  let e' : {f : (E' ⊗[E] A) →ₐ[E'] E' // (RingHom.ker f).comap i = m} ≃
      {q : DegreeOneMaximalIdeal E' (E' ⊗[E] A) // q.val.comap i = m} :=
    Equiv.subtypeEquiv e fun f => by simp only [e, algHomEquivDegreeOneMaximalIdeal_val]
  let e'' := Equiv.subtypeSubtypeEquivSubtypeInter
    (fun q : Ideal (E' ⊗[E] A) => q.IsMaximal ∧ Module.finrank E' ((E' ⊗[E] A) ⧸ q) = 1)
    (fun q => q.comap i = m)
  exact (constantFiberAlgHomEquiv m).symm.trans (e'.trans e'')

/-- There are finitely many degree-one primes in the fiber over a maximal ideal. -/
theorem finite_constantFiberPrime [Finite E'] (m : Ideal A) [m.IsMaximal] :
    Finite (ConstantFiberPrime (E := E) E' m) := by
  let : Field (A ⧸ m) := Ideal.Quotient.field m
  let e := (residueAlgHomEquivConstantFiberPrime (E := E) (E' := E') m).symm
  have : Finite ((A ⧸ m) →ₐ[E] E') := by
    rcases isEmpty_or_nonempty ((A ⧸ m) →ₐ[E] E') with h | h
    · infer_instance
    · obtain ⟨f⟩ := h
      have : Finite (A ⧸ m) := Finite.of_injective f f.injective
      exact Finite.of_injective (fun g : (A ⧸ m) →ₐ[E] E' => (g : A ⧸ m → E'))
        DFunLike.coe_injective
  exact Finite.of_injective e e.injective

/-- A finite enlargement of constants yields exactly the residue degree many degree-one
primes when that degree divides the constant extension degree, and zero otherwise. -/
theorem natCard_constantFiberPrime [Finite E'] (m : Ideal A) [m.IsMaximal] :
    Nat.card (ConstantFiberPrime (E := E) E' m) =
      if Module.finrank E (A ⧸ m) ∣ Module.finrank E E' then Module.finrank E (A ⧸ m) else 0 := by
  let : Field (A ⧸ m) := Ideal.Quotient.field m
  rw [Nat.card_congr (residueAlgHomEquivConstantFiberPrime m).symm]
  split_ifs with h
  · exact FiniteField.natCard_algHom_of_finrank_dvd h
  · have : IsEmpty ((A ⧸ m) →ₐ[E] E') :=
      not_nonempty_iff.mp (mt FiniteField.nonempty_algHom_iff_finrank_dvd.mp h)
    exact Nat.card_eq_zero.mpr (Or.inl ‹_›)

end Fiber

end MaximalLinearCombinations.Weil
