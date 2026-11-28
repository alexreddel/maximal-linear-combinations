module

public import MaximalLinearCombinations.Weil.Interface
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.RingTheory.Localization.LocalizationLocalization
public import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing

/-!
# Places associated to discrete valuation rings

A discrete valuation ring containing `E` and with fraction field `K` determines a place of `K/E`.
If the ring has an `E`-algebra homomorphism to `E`, the place has degree one.
-/

@[expose] public section

namespace MaximalLinearCombinations.Weil.Place

section DVR

variable (E K A : Type*) [Field E] [Field K] [Algebra E K]
  [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [Algebra E A] [Algebra A K] [IsScalarTower E A K] [IsFractionRing A K]

/-- The place whose valuation is the adic valuation of the maximal ideal of a DVR. -/
noncomputable def ofDVR : Place E K where
  v := (IsDiscreteValuationRing.maximalIdeal A).valuation K
  surjective := (IsDiscreteValuationRing.maximalIdeal A).valuation_surjective K
  trivial_on a ha := by
    rw [IsScalarTower.algebraMap_apply E A K]
    apply (IsDiscreteValuationRing.maximalIdeal A).valuation_eq_one_iff_notMem.mpr
    change algebraMap E A a ∉ IsLocalRing.maximalIdeal A
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not]
    exact (isUnit_iff_ne_zero.mpr ha).map (algebraMap E A)

/-- An element of the DVR has positive order exactly when it lies in the maximal ideal. -/
theorem ofDVR_v_lt_one_iff (a : A) :
    (ofDVR E K A).v (algebraMap A K a) < 1 ↔ a ∈ IsLocalRing.maximalIdeal A :=
  (IsDiscreteValuationRing.maximalIdeal A).valuation_lt_one_iff_mem (K := K) a

/-- The DVR is the valuation ring of its associated place, as an `E`-vector space. -/
noncomputable def ofDVR_equivValuationRing : A ≃ₗ[E] (ofDVR E K A).valuationRing := by
  let f : A →ₗ[E] (ofDVR E K A).valuationRing :=
    (IsScalarTower.toAlgHom E A K).toLinearMap.codRestrict _ fun a =>
      (IsDiscreteValuationRing.maximalIdeal A).valuation_le_one (K := K) a
  refine LinearEquiv.ofBijective f ⟨fun a b h => ?_, fun x => ?_⟩
  · exact IsFractionRing.injective A K (congrArg Subtype.val h)
  · obtain ⟨a, ha⟩ := IsDiscreteValuationRing.exists_lift_of_le_one x.property
    exact ⟨a, Subtype.ext ha⟩

/-- A DVR admitting an `E`-algebra homomorphism into `E` determines a degree-one place. -/
theorem ofDVR_deg_eq_one (φ : A →ₐ[E] E) : (ofDVR E K A).deg = 1 := by
  let e := ofDVR_equivValuationRing E K A
  let f : (ofDVR E K A).valuationRing →ₗ[E] E := φ.toLinearMap.comp e.symm.toLinearMap
  have hφ : Function.Surjective φ := fun a => ⟨algebraMap E A a, φ.commutes a⟩
  have hf : Function.Surjective f := hφ.comp e.symm.surjective
  have hker : LinearMap.ker f =
      (ofDVR E K A).maximalIdeal.comap (ofDVR E K A).valuationRing.subtype := by
    ext x
    obtain ⟨a, rfl⟩ := e.surjective x
    change φ (e.symm (e a)) = 0 ↔ (ofDVR E K A).v (algebraMap A K a) < 1
    rw [LinearEquiv.symm_apply_apply, ofDVR_v_lt_one_iff,
      ← IsLocalRing.ker_eq_maximalIdeal φ.toRingHom hφ]
    rfl
  rw [deg, ← hker, (f.quotKerEquivOfSurjective hf).finrank_eq, Module.finrank_self]

end DVR

section AtPrime

variable (E : Type*) [Field E] {B : Type*} [CommRing B] [IsDomain B] [Algebra E B]
variable (p : Ideal B) [p.IsPrime] [IsDiscreteValuationRing (Localization.AtPrime p)]

local instance : IsScalarTower E (Localization.AtPrime p) (FractionRing B) :=
  IsScalarTower.to₁₃₄ E B (Localization.AtPrime p) (FractionRing B)

/-- A prime of `B` whose localization is a DVR defines a place of its fraction field. -/
noncomputable def ofPrimeLocalization : Place E (FractionRing B) :=
  ofDVR E (FractionRing B) (Localization.AtPrime p)

/-- The prime is recovered by testing which elements of `B` have positive order. -/
theorem ofPrimeLocalization_v_lt_one_iff (b : B) :
    (ofPrimeLocalization E p).v (algebraMap B (FractionRing B) b) < 1 ↔ b ∈ p := by
  rw [IsScalarTower.algebraMap_apply B (Localization.AtPrime p) (FractionRing B)]
  exact (ofDVR_v_lt_one_iff E (FractionRing B) (Localization.AtPrime p) _).trans
    (IsLocalization.AtPrime.to_map_mem_maximal_iff _ p b)

/-- Localizing at the kernel of an `E`-valued point gives a degree-one place. -/
theorem ofPrimeLocalization_deg_eq_one (φ : B →ₐ[E] E) (hφ : RingHom.ker φ.toRingHom = p) :
    (ofPrimeLocalization E p).deg = 1 := by
  apply ofDVR_deg_eq_one E (FractionRing B) (Localization.AtPrime p)
  refine IsLocalization.liftAlgHom (f := φ) (M := p.primeCompl) fun b => ?_
  exact isUnit_iff_ne_zero.mpr fun hb =>
    b.property ((SetLike.ext_iff.mp hφ (b : B)).mp (RingHom.mem_ker.mpr hb))

/-- Different primes with DVR localizations determine different places. -/
theorem eq_of_ofPrimeLocalization_eq {q : Ideal B} [q.IsPrime]
    [IsDiscreteValuationRing (Localization.AtPrime q)]
    (h : ofPrimeLocalization E p = ofPrimeLocalization E q) : p = q := by
  ext b
  rw [← ofPrimeLocalization_v_lt_one_iff E p, ← ofPrimeLocalization_v_lt_one_iff E q, h]

end AtPrime

end MaximalLinearCombinations.Weil.Place
