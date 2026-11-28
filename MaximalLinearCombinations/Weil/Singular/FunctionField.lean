module

public import MaximalLinearCombinations.Defs
public import MaximalLinearCombinations.Weil.Singular.AffinePlaces
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.TensorProduct.MvPolynomial
public import Mathlib.RingTheory.TensorProduct.Quotient

/-!
# The function field of an affine plane curve

The base change of the coordinate ring is the coordinate ring of the base-changed
equation. Geometric irreducibility therefore allows us to compare fraction fields
and descend algebraic constants. The two affine coordinates generate the fraction
field and satisfy one nonzero relation.
-/

@[expose] public section

open MvPolynomial IntermediateField
open scoped TensorProduct

namespace MaximalLinearCombinations.Weil

variable {E : Type*} [Field E]

private noncomputable def affineCoordinateRingBaseChange {L : Type*} [Field L] [Algebra E L]
    (f : MvPolynomial (Fin 2) E) :
    L ⊗[E] AffineCoordinateRing f ≃ₐ[L]
      AffineCoordinateRing (map (algebraMap E L) f) := by
  let I := Ideal.span ({f} : Set (MvPolynomial (Fin 2) E))
  let e := algebraTensorAlgEquiv (σ := Fin 2) E L
  let i : MvPolynomial (Fin 2) E →ₐ[E] L ⊗[E] MvPolynomial (Fin 2) E :=
    Algebra.TensorProduct.includeRight
  have h :
      Ideal.span ({map (algebraMap E L) f} : Set (MvPolynomial (Fin 2) L)) =
        (I.map i.toRingHom).map e.toRingEquiv.toRingHom := by
    rw [Ideal.map_map, Ideal.map_span]
    simp only [Set.image_singleton, RingHom.comp_apply]
    change Ideal.span {map (algebraMap E L) f} = Ideal.span {e (1 ⊗ₜ[E] f)}
    rw [algebraTensorAlgEquiv_tmul, one_smul]
  exact (Algebra.TensorProduct.tensorQuotientEquiv L _ L I).trans
    (Ideal.quotientEquivAlg _ _ e h)

/-- The base field is algebraically closed inside the fraction field of the coordinate
ring of a geometrically irreducible affine plane equation. -/
theorem affineFractionRing_algebraic_mem_range {f : MvPolynomial (Fin 2) E}
    [IsDomain (AffineCoordinateRing f)]
    (hf : Irreducible (map (algebraMap E (AlgebraicClosure E)) f))
    {y : FractionRing (AffineCoordinateRing f)} (hy : IsAlgebraic E y) :
    y ∈ Set.range (algebraMap E (FractionRing (AffineCoordinateRing f))) := by
  let A := AffineCoordinateRing f
  let K := FractionRing A
  let L := AlgebraicClosure E
  let B := L ⊗[E] A
  let A' := AffineCoordinateRing (map (algebraMap E L) f)
  let : IsDomain A' := AffineCoordinateRing.isDomain_of_irreducible hf
  let : IsDomain B := (affineCoordinateRingBaseChange (L := L) f).toMulEquiv.isDomain A'
  let J := FractionRing B
  let i : A →ₐ[E] B := Algebra.TensorProduct.includeRight
  have hi : Function.Injective i :=
    Algebra.TensorProduct.includeRight_injective (algebraMap E L).injective
  let g : A →ₐ[E] J := (IsScalarTower.toAlgHom E B J).comp i
  have hg : Function.Injective g :=
    (IsFractionRing.injective B J).comp hi
  let j : K →ₐ[E] J := IsFractionRing.liftAlgHom hg
  have hj (a : A) : j (algebraMap A K a) = algebraMap B J (1 ⊗ₜ[E] a) :=
    IsFractionRing.lift_algebraMap hg a
  have hyJ : IsAlgebraic L (j y) :=
    ((isAlgebraic_algHom_iff j j.injective).mpr hy).tower_top L
  have : Algebra.IsAlgebraic L L⟮j y⟯ :=
    isAlgebraic_adjoin_simple hyJ.isIntegral
  have hbot := eq_bot_of_isAlgClosed_of_isAlgebraic L⟮j y⟯
  obtain ⟨c, hc⟩ : j y ∈ Set.range (algebraMap L J) := by
    have hmem : j y ∈ L⟮j y⟯ := mem_adjoin_simple_self L (j y)
    rw [hbot] at hmem
    exact mem_bot.mp hmem
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective A y
  have hbJ : algebraMap B J (1 ⊗ₜ[E] b) ≠ 0 := by
    have h := (IsFractionRing.injective B J).ne (hi.ne (nonZeroDivisors.ne_zero hb))
    change algebraMap B J (i b) ≠ 0
    simpa only [map_zero] using h
  have ht : (1 : L) ⊗ₜ[E] a = c ⊗ₜ[E] b := by
    apply IsFractionRing.injective B J
    have h := congrArg j hab
    rw [map_div₀, hj, hj, ← hc, div_eq_iff hbJ] at h
    rw [h, IsScalarTower.algebraMap_apply L B J, ← map_mul]
    congr 1
    change (c ⊗ₜ[E] (1 : A)) * (1 ⊗ₜ[E] b) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one E (one_ne_zero : (1 : L) ≠ 0)
  let ψ : B →ₗ[E] A :=
    (TensorProduct.lid E A).toLinearMap.comp (TensorProduct.map φ LinearMap.id)
  have ha : a = φ c • b := by
    have h := congrArg ψ ht
    change (TensorProduct.lid E A) (TensorProduct.map φ LinearMap.id (1 ⊗ₜ[E] a)) =
      (TensorProduct.lid E A) (TensorProduct.map φ LinearMap.id (c ⊗ₜ[E] b)) at h
    simpa only [TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.lid_tmul, hφ, one_smul]
      using h
  refine ⟨φ c, ?_⟩
  rw [← hab, eq_div_iff]
  · rw [ha, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply]
  · simpa only [map_zero] using
      (IsFractionRing.injective A K).ne (nonZeroDivisors.ne_zero hb)

private theorem degreeOf_eq_zero_of_dvd_X_sub_C {f : MvPolynomial (Fin 2) E}
    (hf : f ≠ 0) {i j : Fin 2} (hij : i ≠ j) (c : E)
    (hdvd : f ∣ X j - C c) : f.degreeOf i = 0 := by
  have hX0 : (X j - C c : MvPolynomial (Fin 2) E) ≠ 0 := by
    rw [sub_ne_zero]
    intro h
    have hs : Finsupp.single j (1 : ℕ) ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
    have hcoeff := congrArg (fun q : MvPolynomial (Fin 2) E => q.coeff (Finsupp.single j 1)) h
    exact one_ne_zero (by simpa only [coeff_X_same, coeff_C_of_ne_zero hs] using hcoeff)
  obtain ⟨g, hg⟩ := hdvd
  have hg0 := right_ne_zero_of_mul (hg ▸ hX0)
  have hdeg : (X j - C c : MvPolynomial (Fin 2) E).degreeOf i ≤ 0 := by
    simpa only [degreeOf_X_of_ne hij, degreeOf_C, max_self] using
      degreeOf_sub_le i (X j : MvPolynomial (Fin 2) E) (C c)
  rw [hg, degreeOf_mul_eq hf hg0] at hdeg
  omega

/-- The coordinate functions of an affine plane curve, as elements of its fraction field. -/
private noncomputable abbrev affineCoordinates (f : MvPolynomial (Fin 2) E)
    [IsDomain (AffineCoordinateRing f)] :
    MvPolynomial (Fin 2) E →ₐ[E] FractionRing (AffineCoordinateRing f) :=
  (IsScalarTower.toAlgHom E _ _).comp (Ideal.Quotient.mkₐ E (Ideal.span {f}))

private theorem aeval_affineCoordinates (f : MvPolynomial (Fin 2) E)
    [IsDomain (AffineCoordinateRing f)] :
    aeval (fun i => affineCoordinates f (X i)) = affineCoordinates f :=
  MvPolynomial.algHom_ext fun i => aeval_X _ i

/-- On a geometrically irreducible affine plane curve, some coordinate is transcendental. -/
private theorem exists_transcendental_affineCoordinate {f : MvPolynomial (Fin 2) E}
    [IsDomain (AffineCoordinateRing f)]
    (hf : Irreducible (map (algebraMap E (AlgebraicClosure E)) f)) :
    ∃ i, Transcendental E (affineCoordinates f (X i)) := by
  let A := AffineCoordinateRing f
  let K := FractionRing A
  by_contra! h
  simp only [Transcendental, not_not] at h
  obtain ⟨a, ha⟩ := affineFractionRing_algebraic_mem_range hf (h 0)
  obtain ⟨b, hb⟩ := affineFractionRing_algebraic_mem_range hf (h 1)
  -- Both coordinates are constant on the curve, so `f` divides `X i - c` for both `i`.
  have hdvd (i : Fin 2) (c : E) (hc : algebraMap E K c = affineCoordinates f (X i)) :
      f ∣ X i - C c := by
    have heq : algebraMap A K (Ideal.Quotient.mk (Ideal.span {f}) (X i - C c)) = 0 := by
      change affineCoordinates f (X i - C c) = 0
      rw [← aeval_affineCoordinates, map_sub, aeval_X, aeval_C, hc, sub_self]
    have hzero : Ideal.Quotient.mk (Ideal.span {f}) (X i - C c) = 0 :=
      (IsFractionRing.injective A K) (by simpa only [map_zero] using heq)
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hzero)
  have hirr := irreducible_of_irreducible_map (algebraMap E (AlgebraicClosure E)) hf
  have hdeg0 := degreeOf_eq_zero_of_dvd_X_sub_C hirr.ne_zero (i := 0) (by decide) b (hdvd 1 b hb)
  have hdeg1 := degreeOf_eq_zero_of_dvd_X_sub_C hirr.ne_zero (i := 1) (by decide) a (hdvd 0 a ha)
  have hvars : f.vars = ∅ := by
    ext i
    fin_cases i <;> simp [mem_vars_iff_degreeOf_ne_zero, hdeg0, hdeg1]
  have heq := vars_eq_empty_iff_eq_C.mp hvars
  have hne : f.coeff 0 ≠ 0 := by
    intro h0
    rw [h0, C_0] at heq
    exact hirr.ne_zero heq
  exact hirr.not_isUnit (heq ▸ (isUnit_iff_ne_zero.mpr hne).map C)

/-- The fraction field of the coordinate ring of a geometrically irreducible affine
plane curve is a function field of one variable over the coefficient field. -/
theorem isFunctionField_affineFractionRing {f : MvPolynomial (Fin 2) E}
    [IsDomain (AffineCoordinateRing f)]
    (hf : Irreducible (map (algebraMap E (AlgebraicClosure E)) f)) :
    IsFunctionField E (FractionRing (AffineCoordinateRing f)) := by
  let A := AffineCoordinateRing f
  let K := FractionRing A
  let z : Fin 2 → K := fun i => affineCoordinates f (X i)
  have hq : aeval z = affineCoordinates f := aeval_affineCoordinates f
  obtain ⟨i, hi⟩ : ∃ i, Transcendental E (z i) := exists_transcendental_affineCoordinate hf
  let j : Fin 2 := i + 1
  have hij : i ≠ j := by fin_cases i <;> decide
  have hcases (t : Fin 2) : t = i ∨ t = j := by fin_cases i <;> fin_cases t <;> decide
  have hdep : ¬ AlgebraicIndependent E z := by
    intro H
    have H' := (algebraicIndependent_iff_injective_aeval.mp H)
    apply (irreducible_of_irreducible_map (algebraMap E (AlgebraicClosure E)) hf).ne_zero
    apply H'
    rw [hq, map_zero]
    change algebraMap A K (Ideal.Quotient.mk (Ideal.span {f}) f) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self f), map_zero]
  let L := E⟮z i⟯
  have hJ : IsAlgebraic L (z j) := by
    by_contra ht
    change Transcendental L (z j) at ht
    apply hdep
    apply (AlgebraicIndependent.iff_transcendental_adjoin_image (x := z) j).mpr
    have hsingle (x : Fin 2) (hx : x ≠ j) : x = i := (hcases x).resolve_right hx
    let : Subsingleton {x : Fin 2 // x ≠ j} :=
      ⟨fun a b => Subtype.ext ((hsingle a a.property).trans (hsingle b b.property).symm)⟩
    refine ⟨(algebraicIndependent_singleton_iff (⟨i, hij⟩ : {x : Fin 2 // x ≠ j})).mpr hi, ?_⟩
    have hs : ({j} : Set (Fin 2))ᶜ = {i} := by
      ext x
      refine ⟨hsingle x, ?_⟩
      intro h
      change x = i at h
      subst x
      exact hij
    rw [hs, Set.image_singleton]
    exact (IntermediateField.transcendental_adjoin_iff).mp ht
  let T := L⟮z j⟯
  have hT : T = ⊤ := by
    apply top_unique
    have hmem (t : Fin 2) : z t ∈ T := by
      rcases hcases t with ht | ht
      · rw [ht]
        exact T.algebraMap_mem (⟨z i, mem_adjoin_simple_self E (z i)⟩ : L)
      · rw [ht]
        exact mem_adjoin_simple_self L (z j)
    have hle : Algebra.adjoin E (Set.range z) ≤ (T.restrictScalars E).toSubalgebra :=
      Algebra.adjoin_le (by rintro _ ⟨t, rfl⟩; exact hmem t)
    have hmemA (a : A) : algebraMap A K a ∈ T := by
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
      apply hle
      rw [Algebra.adjoin_range_eq_range_aeval]
      exact ⟨p, by rw [hq]; rfl⟩
    intro u _
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective A u
    exact T.div_mem (hmemA a) (hmemA b)
  have hfin : FiniteDimensional L T := IntermediateField.adjoin.finiteDimensional hJ.isIntegral
  rw [hT] at hfin
  exact ⟨⟨z i, hi, Module.Finite.of_surjective (IntermediateField.topEquiv.toLinearMap)
    IntermediateField.topEquiv.surjective⟩, fun _ => affineFractionRing_algebraic_mem_range hf⟩

end MaximalLinearCombinations.Weil
