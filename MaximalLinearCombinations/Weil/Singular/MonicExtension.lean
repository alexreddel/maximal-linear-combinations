module

public import MaximalLinearCombinations.Weil.Singular.AffinePlaces
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.FieldTheory.SeparableDegree
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
public import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# A finite separable extension from a plane projection

We view an affine equation as a univariate polynomial over the ring of polynomials
in the retained coordinate. If the leading coefficient is a unit and the derivative
is nonzero, Gauss's lemma identifies its degree with the degree of the induced
separable extension of fraction fields.
-/

@[expose] public section

namespace MaximalLinearCombinations.Weil

open IntermediateField

section AdjoinRoot

variable {R A K : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
  [CommRing A] [Field K] [Algebra R A] [Algebra R K] [Algebra A K]
  [IsScalarTower R A K] [IsFractionRing A K]
  [Algebra (FractionRing R) K] [IsScalarTower R (FractionRing R) K]

/-- A quotient by an irreducible polynomial of unit leading coefficient and nonzero
derivative gives a finite separable extension of the fraction field of the coefficient ring.
Its degree is the original polynomial degree. -/
theorem finrank_and_isSeparable_of_adjoinRoot_presentation {p : Polynomial R}
    (e : A ≃ₐ[R] AdjoinRoot p) (hp : Irreducible p) (hu : IsUnit p.leadingCoeff)
    (hd : p.derivative ≠ 0) :
    FiniteDimensional (FractionRing R) K ∧
      Module.finrank (FractionRing R) K = p.natDegree ∧
      Algebra.IsSeparable (FractionRing R) K := by
  let F := FractionRing R
  let y := algebraMap A K (e.symm (AdjoinRoot.root p))
  let u := hu.unit⁻¹
  let P := p * Polynomial.C (u : R)
  have hP : P.Monic := by
    simpa only [P, u, Units.smul_def, Polynomial.smul_eq_C_mul, mul_comm] using
      Polynomial.monic_of_isUnit_leadingCoeff_inv_smul hu
  have hac : Associated p P := by
    refine ⟨Units.map (Polynomial.C : R →+* Polynomial R).toMonoidHom u, ?_⟩
    rfl
  have hPI := hac.irreducible hp
  have hPd : P.derivative ≠ 0 := by
    change (p * Polynomial.C (u : R)).derivative ≠ 0
    rw [Polynomial.derivative_mul, Polynomial.derivative_C, mul_zero, add_zero]
    exact mul_ne_zero hd (Polynomial.C_ne_zero.mpr u.ne_zero)
  have hPn : P.natDegree = p.natDegree := by
    change (p * Polynomial.C (u : R)).natDegree = p.natDegree
    rw [Polynomial.natDegree_mul hp.ne_zero (Polynomial.C_ne_zero.mpr u.ne_zero),
      Polynomial.natDegree_C, add_zero]
  let q := P.map (algebraMap R F)
  have hqM : q.Monic := hP.map _
  have hqI : Irreducible q := hP.irreducible_iff_irreducible_map_fraction_map.mp hPI
  have hqD : q.derivative ≠ 0 := by
    change (P.map (algebraMap R F)).derivative ≠ 0
    rw [Polynomial.derivative_map]
    exact (Polynomial.map_ne_zero_iff (IsFractionRing.injective R F)).mpr hPd
  have hqSep : q.Separable := (Polynomial.separable_iff_derivative_ne_zero hqI).mpr hqD
  let ι : AdjoinRoot p →ₐ[R] K := (IsScalarTower.toAlgHom R A K).comp e.symm.toAlgHom
  have hy_eval (r : Polynomial R) :
      Polynomial.aeval y r = algebraMap A K (e.symm (AdjoinRoot.mk p r)) := by
    change Polynomial.aeval (ι (AdjoinRoot.root p)) r = _
    rw [Polynomial.aeval_algHom_apply, AdjoinRoot.aeval_eq]
    rfl
  have hy_map (r : Polynomial R) :
      Polynomial.aeval y (r.map (algebraMap R F)) = Polynomial.aeval y r := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, ← IsScalarTower.algebraMap_eq,
      Polynomial.aeval_def]
  have hyq : Polynomial.aeval y q = 0 := by
    change Polynomial.aeval y (P.map (algebraMap R F)) = 0
    rw [hy_map]
    change Polynomial.aeval y (p * Polynomial.C (u : R)) = 0
    rw [map_mul, hy_eval p, AdjoinRoot.mk_self, map_zero, map_zero, zero_mul]
  have hmin : minpoly F y = q := (minpoly.eq_of_irreducible_of_monic hqI hyq hqM).symm
  have hsep : IsSeparable F y := by
    rw [IsSeparable, hmin]
    exact hqSep
  let S := F⟮y⟯
  have htop : S = ⊤ := by
    apply top_unique
    have ha (a : A) : algebraMap A K a ∈ S := by
      obtain ⟨r, hr⟩ := AdjoinRoot.mk_surjective (e a)
      have he : e.symm (AdjoinRoot.mk p r) = a := by rw [hr, AlgEquiv.symm_apply_apply]
      rw [← he, ← hy_eval, ← hy_map]
      apply algebra_adjoin_le_adjoin F {y}
      rw [Algebra.adjoin_singleton_eq_range_aeval]
      exact ⟨r.map (algebraMap R F), rfl⟩
    intro v _
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective A v
    exact S.div_mem (ha a) (ha b)
  have hfin : FiniteDimensional F S := adjoin.finiteDimensional hsep.isIntegral
  have hdeg : Module.finrank F S = p.natDegree := by
    rw [adjoin.finrank hsep.isIntegral, hmin]
    change (P.map (algebraMap R F)).natDegree = p.natDegree
    rw [Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective R F), hPn]
  have hseps : Algebra.IsSeparable F S :=
    (isSeparable_adjoin_simple_iff_isSeparable F K).mpr hsep
  rw [htop] at hfin hdeg hseps
  have eTop : (⊤ : IntermediateField F K) ≃ₐ[F] K := IntermediateField.topEquiv
  exact ⟨Module.Finite.of_surjective eTop.toLinearMap eTop.surjective,
    eTop.toLinearEquiv.finrank_eq.symm.trans hdeg, AlgEquiv.Algebra.isSeparable eTop⟩

end AdjoinRoot

section Affine

open MvPolynomial

variable {E : Type*} [Field E]

/-- View the affine coordinate ring as adjoining a root of the equation to the
polynomial ring in the retained coordinate. -/
noncomputable def affineAdjoinRootEquiv (f : MvPolynomial (Fin 2) E) :
    AffineCoordinateRing f ≃ₐ[E] AdjoinRoot (finSuccEquiv E 1 f) := by
  apply Ideal.quotientEquivAlg _ _ (finSuccEquiv E 1)
  rw [Ideal.map_span, Set.image_singleton]
  rfl

@[simp]
theorem affineAdjoinRootEquiv_mk (f g : MvPolynomial (Fin 2) E) :
    affineAdjoinRootEquiv f (Ideal.Quotient.mk _ g) =
      AdjoinRoot.mk _ (finSuccEquiv E 1 g) := by
  apply Ideal.quotientEquivAlg_mk

/-- The algebra of the coordinate ring over the polynomial ring in the retained
coordinate. Its generator maps to the class of the second affine coordinate. -/
noncomputable abbrev affinePolynomialAlgebra (f : MvPolynomial (Fin 2) E) :
    Algebra (MvPolynomial (Fin 1) E) (AffineCoordinateRing f) :=
  ((affineAdjoinRootEquiv f).symm.toRingEquiv.toRingHom.comp (algebraMap _ _)).toAlgebra

/-- The affine coordinate ring and its root presentation as algebras over the
retained polynomial coordinate. -/
noncomputable def affineAdjoinRootAlgEquiv (f : MvPolynomial (Fin 2) E) :
    letI := affinePolynomialAlgebra f
    AffineCoordinateRing f ≃ₐ[MvPolynomial (Fin 1) E] AdjoinRoot (finSuccEquiv E 1 f) := by
  letI := affinePolynomialAlgebra f
  exact AlgEquiv.ofRingEquiv (f := (affineAdjoinRootEquiv f).toRingEquiv) fun r =>
    (affineAdjoinRootEquiv f).apply_symm_apply (algebraMap _ _ r)

/-- The retained coordinate algebra is compatible with the original coefficient algebra. -/
theorem isScalarTower_affinePolynomialAlgebra (f : MvPolynomial (Fin 2) E) :
    letI := affinePolynomialAlgebra f
    IsScalarTower E (MvPolynomial (Fin 1) E) (AffineCoordinateRing f) := by
  let := affinePolynomialAlgebra f
  apply IsScalarTower.of_algebraMap_eq
  intro a
  change algebraMap E (AffineCoordinateRing f) a = (affineAdjoinRootEquiv f).symm
    (algebraMap (MvPolynomial (Fin 1) E) _ (algebraMap E _ a))
  rw [← IsScalarTower.algebraMap_apply]
  exact ((affineAdjoinRootEquiv f).symm.commutes a).symm

/-- The generator of the retained polynomial ring maps to the second affine coordinate. -/
theorem affinePolynomialAlgebra_X (f : MvPolynomial (Fin 2) E) :
    letI := affinePolynomialAlgebra f
    algebraMap (MvPolynomial (Fin 1) E) (AffineCoordinateRing f) (X 0) =
      Ideal.Quotient.mk _ (X 1) := by
  let := affinePolynomialAlgebra f
  apply (affineAdjoinRootAlgEquiv f).injective
  rw [(affineAdjoinRootAlgEquiv f).commutes]
  change AdjoinRoot.mk _ (Polynomial.C (X (0 : Fin 1))) =
    affineAdjoinRootEquiv f (Ideal.Quotient.mk _ (X 1))
  rw [affineAdjoinRootEquiv_mk]
  congr 1
  exact (finSuccEquiv_X_succ (R := E) (j := 0)).symm

/-- The retained polynomial coordinate embeds when the equation has positive degree in
the other coordinate. -/
theorem faithfulSMul_affinePolynomialAlgebra (f : MvPolynomial (Fin 2) E)
    (hf : 0 < (finSuccEquiv E 1 f).natDegree) :
    letI := affinePolynomialAlgebra f
    FaithfulSMul (MvPolynomial (Fin 1) E) (AffineCoordinateRing f) := by
  let := affinePolynomialAlgebra f
  apply (faithfulSMul_iff_algebraMap_injective _ _).mpr
  intro a b h
  have hinj := AdjoinRoot.of.injective_of_degree_ne_zero
    (Polynomial.natDegree_pos_iff_degree_pos.mp hf).ne'
  apply hinj
  simpa only [← AdjoinRoot.algebraMap_eq, ← (affineAdjoinRootAlgEquiv f).commutes] using
    congrArg (affineAdjoinRootAlgEquiv f) h

/-- The retained plane coordinate is transcendental in the fraction field whenever
the equation has positive degree in the other coordinate. -/
theorem affineFractionRing_transcendental_X_one (f : MvPolynomial (Fin 2) E)
    [IsDomain (AffineCoordinateRing f)] (hf : 0 < (finSuccEquiv E 1 f).natDegree) :
    Transcendental E (algebraMap (AffineCoordinateRing f)
      (FractionRing (AffineCoordinateRing f)) (Ideal.Quotient.mk _ (X 1))) := by
  let R := MvPolynomial (Fin 1) E
  let A := AffineCoordinateRing f
  let K := FractionRing A
  let := affinePolynomialAlgebra f
  have : IsScalarTower E R A := isScalarTower_affinePolynomialAlgebra f
  have : FaithfulSMul R A := faithfulSMul_affinePolynomialAlgebra f hf
  have hx := (MvPolynomial.algebraicIndependent_X (Fin 1) E).transcendental 0
  have hA := (transcendental_algebraMap_iff
    (FaithfulSMul.algebraMap_injective R A)).mpr hx
  rw [affinePolynomialAlgebra_X f] at hA
  exact (transcendental_algebraMap_iff (IsFractionRing.injective A K)).mpr hA

/-- The leading coefficient of the univariate equation gives the coefficient of the
pure power of the first variable when that leading coefficient is constant. -/
theorem coeff_single_zero_of_finSuccEquiv_leadingCoeff {f : MvPolynomial (Fin 2) E}
    {c : E} (hc : (finSuccEquiv E 1 f).leadingCoeff = C c) :
    f.coeff (Finsupp.single 0 (finSuccEquiv E 1 f).natDegree) = c := by
  rw [← Polynomial.coeff_natDegree] at hc
  have h := congrArg (fun g : MvPolynomial (Fin 1) E => g.coeff 0) hc
  rwa [finSuccEquiv_coeff_coeff, Finsupp.cons_zero_eq_single_zero, coeff_zero_C] at h

/-- The induced field structure over the fraction field of the retained coordinate. -/
noncomputable abbrev affineFractionAlgebra (f : MvPolynomial (Fin 2) E)
    [IsDomain (AffineCoordinateRing f)] (hf : 0 < (finSuccEquiv E 1 f).natDegree) :
    Algebra (FractionRing (MvPolynomial (Fin 1) E)) (FractionRing (AffineCoordinateRing f)) := by
  letI := affinePolynomialAlgebra f
  let := faithfulSMul_affinePolynomialAlgebra f hf
  exact FractionRing.liftAlgebra _ _

/-- A projected affine equation gives a finite separable extension of the rational
function field in the retained coordinate. -/
theorem affineFractionRing_finite_separable {f : MvPolynomial (Fin 2) E}
    [IsDomain (AffineCoordinateRing f)] (hf : Irreducible f)
    (hpos : 0 < (finSuccEquiv E 1 f).natDegree)
    (hu : IsUnit (finSuccEquiv E 1 f).leadingCoeff)
    (hd : (finSuccEquiv E 1 f).derivative ≠ 0) :
    letI := affineFractionAlgebra f hpos
    FiniteDimensional (FractionRing (MvPolynomial (Fin 1) E))
        (FractionRing (AffineCoordinateRing f)) ∧
      Module.finrank (FractionRing (MvPolynomial (Fin 1) E))
        (FractionRing (AffineCoordinateRing f)) = (finSuccEquiv E 1 f).natDegree ∧
      Algebra.IsSeparable (FractionRing (MvPolynomial (Fin 1) E))
        (FractionRing (AffineCoordinateRing f)) := by
  let R := MvPolynomial (Fin 1) E
  let K := FractionRing (AffineCoordinateRing f)
  let := affinePolynomialAlgebra f
  let := faithfulSMul_affinePolynomialAlgebra f hpos
  let := affineFractionAlgebra f hpos
  have : IsScalarTower R (FractionRing R) K := FractionRing.isScalarTower_liftAlgebra R K
  exact finrank_and_isSeparable_of_adjoinRoot_presentation (affineAdjoinRootAlgEquiv f)
    ((MulEquiv.irreducible_iff (finSuccEquiv E 1).toMulEquiv).mpr hf) hu hd

end Affine

end MaximalLinearCombinations.Weil
