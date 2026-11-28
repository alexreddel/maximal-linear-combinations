module

public import MaximalLinearCombinations.Weil.Singular.AffineSmooth
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
public import Mathlib.RingTheory.KrullDimension.Polynomial

/-!
# The local ring at a singular point has nonprincipal maximal ideal

At a singular point the first-order evaluation map descends to the local ring. The coordinate
differences then give two independent directions in the square-zero ideal of the target.
-/

@[expose] public section

open MvPolynomial
open scoped nonZeroDivisors

namespace MaximalLinearCombinations.Weil.AffinePoint

variable {E : Type*} [Field E]

/-- Simultaneously evaluate a polynomial and its two first partial derivatives. -/
private noncomputable def firstOrderEvaluation (a : Fin 2 → E) :
    MvPolynomial (Fin 2) E →ₐ[E] TrivSqZeroExt E (E × E) where
  toFun g := (MvPolynomial.eval a g,
    MvPolynomial.eval a (pderiv 0 g), MvPolynomial.eval a (pderiv 1 g))
  map_one' := by apply TrivSqZeroExt.ext <;> simp
  map_zero' := by apply TrivSqZeroExt.ext <;> simp
  map_add' g h := by
    apply TrivSqZeroExt.ext
    · exact map_add (MvPolynomial.eval a) g h
    · have hAdd (i : Fin 2) : MvPolynomial.eval a (pderiv i (g + h)) =
          MvPolynomial.eval a (pderiv i g) + MvPolynomial.eval a (pderiv i h) := by simp
      exact Prod.ext (hAdd 0) (hAdd 1)
  map_mul' g h := by
    apply TrivSqZeroExt.ext
    · exact map_mul (MvPolynomial.eval a) g h
    · have hMul (i : Fin 2) : MvPolynomial.eval a (pderiv i (g * h)) =
          MvPolynomial.eval a g * MvPolynomial.eval a (pderiv i h) +
            MvPolynomial.eval a (pderiv i g) * MvPolynomial.eval a h := by
        simp [mul_comm]
      exact Prod.ext (hMul 0) (hMul 1)
  commutes' c := by
    apply TrivSqZeroExt.ext
    · change MvPolynomial.eval a (C c) = c
      exact eval_C c
    · change (MvPolynomial.eval a (pderiv 0 (C c)), MvPolynomial.eval a (pderiv 1 (C c))) = (0, 0)
      simp

/-- The maximal ideal of the local ring at a singular affine plane point is not principal. -/
theorem not_isPrincipal_local_maximalIdeal_of_singular {f : MvPolynomial (Fin 2) E}
    (p : AffinePoint f) (hp : ¬ p.IsNonsingular) :
    ¬ (IsLocalRing.maximalIdeal (Localization.AtPrime p.maximalIdeal)).IsPrincipal := by
  let a : Fin 2 → E := ![p.val.1, p.val.2]
  let B := AffineCoordinateRing f
  let A := Localization.AtPrime p.maximalIdeal
  let D := TrivSqZeroExt E (E × E)
  let j := firstOrderEvaluation a
  have hd (i : Fin 2) : MvPolynomial.eval a (pderiv i f) = 0 :=
    not_ne_iff.mp (fun h => hp ⟨i, h⟩)
  have hf : j f = 0 := by
    apply TrivSqZeroExt.ext
    · exact p.property
    · exact Prod.ext (hd 0) (hd 1)
  let q : MvPolynomial (Fin 2) E →+* B := Ideal.Quotient.mk _
  let φ : B →ₐ[E] D := Ideal.Quotient.liftₐ _ j <| by
    intro g hg
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hg
    rw [map_mul, hf, zero_mul]
  have hφ (g : MvPolynomial (Fin 2) E) : φ (q g) = j g := Ideal.Quotient.lift_mk _ _ _
  have hfst (b : B) : (φ b).fst = p.eval b := by
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective b
    change (φ (q g)).fst = _
    rw [hφ, eval_mk]
    rfl
  have hunit (b : p.maximalIdeal.primeCompl) : IsUnit (φ b) := by
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, hfst, isUnit_iff_ne_zero]
    exact fun h => b.property (p.mem_maximalIdeal b |>.mpr h)
  let η : A →ₐ[E] D := IsLocalization.liftAlgHom (f := φ) hunit
  have hη (b : B) : η (algebraMap B A b) = φ b := IsLocalization.lift_eq hunit b
  let ψ : A →ₐ[E] E := (TrivSqZeroExt.fstHom E E (E × E)).comp η
  have hψ : Function.Surjective ψ := fun c => ⟨algebraMap E A c, ψ.commutes c⟩
  let t (i : Fin 2) : A := algebraMap B A (q (X i - C (a i)))
  have ht (i : Fin 2) : t i ∈ IsLocalRing.maximalIdeal A := by
    change algebraMap B A (q (X i - C (a i))) ∈ _
    rw [IsLocalization.AtPrime.to_map_mem_maximal_iff A p.maximalIdeal, mem_maximalIdeal]
    change p.eval (Ideal.Quotient.mk _ (X i - C (a i))) = 0
    simp [a]
  have ht₀ : η (t 0) = TrivSqZeroExt.inr (1, 0) := by
    dsimp only [t]
    rw [hη, hφ]
    apply TrivSqZeroExt.ext
    · change MvPolynomial.eval a (X 0 - C (a 0)) = 0
      simp
    · change (MvPolynomial.eval a (pderiv 0 (X 0 - C (a 0))),
        MvPolynomial.eval a (pderiv 1 (X 0 - C (a 0)))) = (1, 0)
      simp [pderiv_X_of_ne (show (0 : Fin 2) ≠ 1 by decide)]
  have ht₁ : η (t 1) = TrivSqZeroExt.inr (0, 1) := by
    dsimp only [t]
    rw [hη, hφ]
    apply TrivSqZeroExt.ext
    · change MvPolynomial.eval a (X 1 - C (a 1)) = 0
      simp
    · change (MvPolynomial.eval a (pderiv 0 (X 1 - C (a 1))),
        MvPolynomial.eval a (pderiv 1 (X 1 - C (a 1)))) = (0, 1)
      simp [pderiv_X_of_ne (show (1 : Fin 2) ≠ 0 by decide)]
  rintro ⟨π, hπ : IsLocalRing.maximalIdeal A = Ideal.span {π}⟩
  have hπm : π ∈ IsLocalRing.maximalIdeal A := hπ ▸ Ideal.mem_span_singleton_self π
  have hπ₀ : (η π).fst = 0 := by
    change π ∈ RingHom.ker ψ.toRingHom
    rwa [IsLocalRing.ker_eq_maximalIdeal ψ.toRingHom hψ]
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (hπ ▸ ht 0)
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp (hπ ▸ ht 1)
  have hc' := congrArg (fun y : A => (η y).snd) hc
  have hd' := congrArg (fun y : A => (η y).snd) hd
  change (η (c * π)).snd = (η (t 0)).snd at hc'
  change (η (d * π)).snd = (η (t 1)).snd at hd'
  have hmul (y : A) : (η (y * π)).snd = (η y).fst • (η π).snd := by
    rw [map_mul]
    change (η y).fst • (η π).snd + MulOpposite.op (η π).fst • (η y).snd = _
    rw [hπ₀, MulOpposite.op_zero, zero_smul, add_zero]
  rw [hmul, ht₀] at hc'
  rw [hmul, ht₁] at hd'
  have hc₁ : (η c).fst * (η π).snd.1 = 1 := congrArg Prod.fst hc'
  have hc₂ : (η c).fst * (η π).snd.2 = 0 := congrArg Prod.snd hc'
  have hd₂ : (η d).fst * (η π).snd.2 = 1 := congrArg Prod.snd hd'
  have hc₀ : (η c).fst ≠ 0 := by intro h; simp [h] at hc₁
  have hπ₂ : (η π).snd.2 = 0 := (mul_eq_zero.mp hc₂).resolve_left hc₀
  simp [hπ₂] at hd₂

/-- The local ring of an affine plane domain at a singular point is not a DVR. -/
theorem not_isDiscreteValuationRing_of_singular {f : MvPolynomial (Fin 2) E}
    [IsDomain (AffineCoordinateRing f)] (p : AffinePoint f) (hp : ¬ p.IsNonsingular) :
    ¬ IsDiscreteValuationRing (Localization.AtPrime p.maximalIdeal) := by
  intro h
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (Localization.AtPrime p.maximalIdeal)
  exact p.not_isPrincipal_local_maximalIdeal_of_singular hp ⟨⟨π, hπ.maximalIdeal_eq⟩⟩

private theorem affineCoordinateRing_dim_le_one {f : MvPolynomial (Fin 2) E} (hf : f ≠ 0) :
    ringKrullDim (AffineCoordinateRing f) ≤ 1 := by
  apply ENat.WithBot.add_le_add_one_right_iff.mp
  rw [one_add_one_eq_two]
  have hpoly : ringKrullDim (MvPolynomial (Fin 2) E) = 2 := by
    simp [ringKrullDim_eq_zero_of_field]
  have h := ringKrullDim_quotient_succ_le_of_nonZeroDivisor (mem_nonZeroDivisors_iff_ne_zero.mpr hf)
  rw [hpoly] at h
  exact h

/-- A singular point on an irreducible affine plane curve has a nonnormal local ring. -/
theorem not_isIntegrallyClosed_of_singular {f : MvPolynomial (Fin 2) E} (hf : Irreducible f)
    (p : AffinePoint f) (hp : ¬ p.IsNonsingular) :
    ¬ IsIntegrallyClosed (Localization.AtPrime p.maximalIdeal) := by
  intro hclosed
  have := AffineCoordinateRing.isDomain_of_irreducible hf
  let A := Localization.AtPrime p.maximalIdeal
  have hfield : ¬ IsField A := by
    intro h
    apply p.not_isPrincipal_local_maximalIdeal_of_singular hp
    rw [IsLocalRing.isField_iff_maximalIdeal_eq.mp h]
    infer_instance
  have hdim : Ring.DimensionLEOne A := by
    have h : Ring.KrullDimLE 1 A := Ring.krullDimLE_iff.mpr (calc
      ringKrullDim A = p.maximalIdeal.height :=
        IsLocalization.AtPrime.ringKrullDim_eq_height p.maximalIdeal A
      _ ≤ ringKrullDim (AffineCoordinateRing f) := Ideal.height_le_ringKrullDim_of_ne_top
        Ideal.IsPrime.ne_top'
      _ ≤ 1 := affineCoordinateRing_dim_le_one hf.ne_zero)
    exact ⟨fun hI hP => (Ring.krullDimLE_one_iff_of_isPrime_bot.mp h) _ hI hP⟩
  have hDedekind : IsDedekindDomain A :=
    (isDedekindDomain_iff A (FractionRing A)).mpr
      ⟨inferInstance, inferInstance, hdim, (isIntegrallyClosed_iff (FractionRing A)).mp hclosed⟩
  exact (p.not_isDiscreteValuationRing_of_singular hp)
    (((IsDiscreteValuationRing.TFAE A hfield).out 3 1).mp hDedekind)

/-- Every singular point has a globally integral function outside its local ring. -/
theorem exists_integral_notMem_localRing_of_singular {f : MvPolynomial (Fin 2) E}
    [IsDomain (AffineCoordinateRing f)] (hf : Irreducible f) (p : AffinePoint f)
    (hp : ¬ p.IsNonsingular) :
    ∃ x : FractionRing (AffineCoordinateRing f), IsIntegral (AffineCoordinateRing f) x ∧
      x ∉ Set.range (algebraMap (Localization.AtPrime p.maximalIdeal)
        (FractionRing (AffineCoordinateRing f))) := by
  let B := AffineCoordinateRing f
  let A := Localization.AtPrime p.maximalIdeal
  let K := FractionRing B
  by_contra! h
  apply p.not_isIntegrallyClosed_of_singular hf hp
  apply (isIntegrallyClosed_iff K).mpr
  intro x hx
  obtain ⟨s, hs⟩ := hx.exists_multiple_integral_of_isLocalization p.maximalIdeal.primeCompl x
  obtain ⟨u, hu⟩ := IsLocalization.map_units A s
  obtain ⟨y, hy⟩ := h (s • x) hs
  refine ⟨(↑(u⁻¹) : A) * y, ?_⟩
  rw [map_mul, hy, Submonoid.smul_def, Algebra.smul_def, IsScalarTower.algebraMap_apply B A K,
    ← hu, ← mul_assoc, ← map_mul]
  simp

end MaximalLinearCombinations.Weil.AffinePoint
