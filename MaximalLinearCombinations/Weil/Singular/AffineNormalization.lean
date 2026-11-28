module

public import MaximalLinearCombinations.Weil.Singular.AffineSingular
public import MaximalLinearCombinations.Weil.Singular.MonicExtension
public import MaximalLinearCombinations.Weil.Singular.NormalizationDefect
public import MaximalLinearCombinations.Weil.Singular.NormalizationFiber
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure

/-!
# The affine normalization quotient

A finite separable presentation over the fraction field of an integrally closed Noetherian
base gives a finite normalization. Each rational singular point contributes an independent
class to the quotient of the normalization by the affine coordinate ring.
-/

@[expose] public section

open Function MvPolynomial
open scoped TensorProduct

namespace MaximalLinearCombinations.Weil

/-- A polynomial presentation with unit leading coefficient is integral over its
coefficient ring. -/
theorem isIntegral_of_adjoinRoot_presentation {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] {P : Polynomial R} (e : A ≃ₐ[R] AdjoinRoot P)
    (hP : IsUnit P.leadingCoeff) : Algebra.IsIntegral R A := by
  have h := (Polynomial.monic_of_isUnit_leadingCoeff_inv_smul hP).quotient_isIntegral
    (Submodule.smul_of_tower_mem _ hP.unit⁻¹.val (Ideal.mem_span_singleton_self P))
  exact ⟨fun a => (isIntegral_algEquiv e).mp (h (e a))⟩

/-- Integral closure is finite over an integral intermediate ring if the base satisfies the
finite separable integral-closure theorem. -/
theorem finite_integralClosure_of_separable {R F A K : Type*} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [IsIntegrallyClosed R] [Field F] [Algebra R F] [IsFractionRing R F]
    [CommRing A] [Algebra R A] [Algebra.IsIntegral R A]
    [Field K] [Algebra R K] [Algebra F K] [IsScalarTower R F K] [FiniteDimensional F K]
    [Algebra.IsSeparable F K] [Algebra A K] [IsScalarTower R A K] :
    Module.Finite A (integralClosure A K) := by
  have hB : integralClosure R K = (integralClosure A K).restrictScalars R := by
    ext x
    change IsIntegral R x ↔ IsIntegral A x
    exact ⟨IsIntegral.tower_top, isIntegral_trans x⟩
  have hfin : Module.Finite R (integralClosure R K) :=
    IsIntegralClosure.finite R F K (integralClosure R K)
  have hfin' : Module.Finite R ((integralClosure A K).restrictScalars R) := hB ▸ hfin
  have : Module.Finite R (integralClosure A K) := hfin'
  exact Module.Finite.of_restrictScalars_finite R A (integralClosure A K)

/-- An irreducible affine plane equation with unit leading coefficient and nonzero derivative
in the eliminated coordinate has finite normalization. -/
theorem finite_affineNormalization_of_projection {E : Type*} [Field E]
    {f : MvPolynomial (Fin 2) E} [IsDomain (AffineCoordinateRing f)]
    (hf : Irreducible f) (hu : IsUnit (finSuccEquiv E 1 f).leadingCoeff)
    (hd : (finSuccEquiv E 1 f).derivative ≠ 0) :
    Module.Finite (AffineCoordinateRing f)
      (integralClosure (AffineCoordinateRing f) (FractionRing (AffineCoordinateRing f))) := by
  let R := MvPolynomial (Fin 1) E
  let A := AffineCoordinateRing f
  let K := FractionRing A
  let F := FractionRing R
  let := affinePolynomialAlgebra f
  have hpos : 0 < (finSuccEquiv E 1 f).natDegree :=
    Nat.pos_of_ne_zero fun h => hd (Polynomial.derivative_of_natDegree_zero h)
  have := faithfulSMul_affinePolynomialAlgebra f hpos
  let : Algebra F K := FractionRing.liftAlgebra R K
  have hP : Irreducible (finSuccEquiv E 1 f) :=
    (MulEquiv.irreducible_iff (finSuccEquiv E 1).toMulEquiv).mpr hf
  obtain ⟨hfin, _, hsep⟩ := finrank_and_isSeparable_of_adjoinRoot_presentation
    (K := K) (affineAdjoinRootAlgEquiv f) hP hu hd
  have := isIntegral_of_adjoinRoot_presentation (affineAdjoinRootAlgEquiv f) hu
  exact finite_integralClosure_of_separable (R := R) (F := F)

/-- Independent classes of the normalization modulo the coordinate ring, one for each
rational singular point. -/
theorem exists_independent_normalization_classes {E : Type*} [Field E] [Finite E]
    {f : MvPolynomial (Fin 2) E} [IsDomain (AffineCoordinateRing f)] (hf : Irreducible f)
    [Module.Finite (AffineCoordinateRing f)
      (integralClosure (AffineCoordinateRing f) (FractionRing (AffineCoordinateRing f)))] :
    ∃ x : {p : AffinePoint f // ¬ p.IsNonsingular} →
      (integralClosure (AffineCoordinateRing f) (FractionRing (AffineCoordinateRing f)) ⧸
        LinearMap.range (Algebra.linearMap (AffineCoordinateRing f)
          (integralClosure (AffineCoordinateRing f) (FractionRing (AffineCoordinateRing f))))),
      LinearIndependent E x := by
  let A := AffineCoordinateRing f
  let K := FractionRing A
  let B := integralClosure A K
  let W : Submodule A B := LinearMap.range (Algebra.linearMap A B)
  let S := {p : AffinePoint f // ¬ p.IsNonsingular}
  let I (p : S) := p.val.maximalIdeal
  have hI : Pairwise (IsCoprime on I) := by
    intro p q hpq
    apply Ideal.isCoprime_of_isMaximal
    intro h
    exact hpq (Subtype.ext (AffinePoint.eq_of_maximalIdeal_eq h))
  have hfiber (p : S) : Nontrivial ((A ⧸ I p) ⊗[A] (B ⧸ W)) := by
    obtain ⟨x, hx, hlocal⟩ := p.val.exists_integral_notMem_localRing_of_singular hf p.property
    exact normalizationFiber_nontrivial_of_notMem_localRing (I p) hx hlocal
  exact exists_independent_defect_classes E I hI hfiber

/-- Independent classes contributed by singular points have integral representatives in the
fraction field of the plane curve. -/
theorem exists_independent_integral_functions {E : Type*} [Field E] [Finite E]
    {f : MvPolynomial (Fin 2) E} [IsDomain (AffineCoordinateRing f)] (hf : Irreducible f)
    [Module.Finite (AffineCoordinateRing f)
      (integralClosure (AffineCoordinateRing f) (FractionRing (AffineCoordinateRing f)))] :
    let A := AffineCoordinateRing f
    let K := FractionRing A
    let W := (LinearMap.range (Algebra.linearMap A K)).restrictScalars E
    ∃ x : {p : AffinePoint f // ¬ p.IsNonsingular} → K,
      (∀ p, IsIntegral A (x p)) ∧ LinearIndependent E (W.mkQ ∘ x) := by
  classical
  let A := AffineCoordinateRing f
  let K := FractionRing A
  let W : Submodule E K := (LinearMap.range (Algebra.linearMap A K)).restrictScalars E
  let B := integralClosure A K
  let U : Submodule A B := LinearMap.range (Algebra.linearMap A B)
  let ι := {p : AffinePoint f // ¬ p.IsNonsingular}
  let e : B →ₗ[E] K := (B.restrictScalars E).val.toLinearMap
  obtain ⟨x, hx⟩ := exists_independent_normalization_classes hf
  choose y hy using fun p => U.mkQ_surjective (x p)
  change ∃ x : ι → K, (∀ p, IsIntegral A (x p)) ∧ LinearIndependent E (W.mkQ ∘ x)
  refine ⟨e ∘ y, fun p => (y p).property, ?_⟩
  let g := W.mkQ.comp e
  have hk : U.restrictScalars E = LinearMap.ker g := by
    ext b
    change b ∈ U ↔ W.mkQ (e b) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨a, rfl⟩
    · rintro ⟨a, ha⟩
      exact ⟨a, Subtype.ext ha⟩
  let φ := (U.restrictScalars E).liftQ g hk.le
  have hφ : LinearMap.ker φ = ⊥ := Submodule.ker_liftQ_eq_bot' _ _ hk
  have heq : φ ∘ x = W.mkQ ∘ e ∘ y := by
    funext p
    change φ (x p) = W.mkQ (e (y p))
    rw [← hy p]
    rfl
  rw [← heq]
  exact hx.map' φ hφ

end MaximalLinearCombinations.Weil
