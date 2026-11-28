module

public import MaximalLinearCombinations.Weil.Smooth.BoundedPlaceDegree
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
public import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Valuation.Integral

/-!
# Places centered on a Dedekind domain

A height-one prime of a Dedekind algebra determines a place on its fraction
field. A place with nonzero center on the algebra is recovered from that prime.
Its degree is the dimension of the quotient by the prime.
-/

@[expose] public section

open IsDedekindDomain

namespace MaximalLinearCombinations.Weil.Place

variable {E L B : Type*} [Field E] [Field L] [Algebra E L] [CommRing B] [Algebra B L]

/-- The center of a place on a ring of functions that are regular at the place. -/
noncomputable def centerIdeal (Q : Place E L)
    (h : ∀ b : B, Q.v (algebraMap B L b) ≤ 1) : Ideal B :=
  (IsLocalRing.maximalIdeal Q.v.valuationSubring).comap
    ((algebraMap B L).codRestrict Q.v.valuationSubring.toSubring h)

/-- A function belongs to the center exactly when it vanishes at the place. -/
theorem mem_centerIdeal_iff (Q : Place E L)
    (h : ∀ b : B, Q.v (algebraMap B L b) ≤ 1) (b : B) :
    b ∈ Q.centerIdeal h ↔ Q.v (algebraMap B L b) < 1 :=
  Valuation.mem_maximalIdeal_iff L Q.v

instance centerIdeal_isPrime (Q : Place E L)
    (h : ∀ b : B, Q.v (algebraMap B L b) ≤ 1) : (Q.centerIdeal h).IsPrime := by
  unfold centerIdeal
  exact Ideal.comap_isPrime _ _

/-- Regularity at a place extends from a ring to its integral extensions in the field. -/
theorem v_algebraMap_le_one_of_isIntegral (Q : Place E L) {A : Type*} [CommRing A]
    [Algebra A B] [Algebra A L] [IsScalarTower A B L] [Algebra.IsIntegral A B]
    (h : ∀ a : A, Q.v (algebraMap A L a) ≤ 1) (b : B) :
    Q.v (algebraMap B L b) ≤ 1 := by
  let i := (algebraMap A L).codRestrict Q.v.valuationSubring.toSubring h
  let : Algebra A Q.v.valuationSubring := i.toAlgebra
  have : IsScalarTower A Q.v.valuationSubring L := .of_algebraMap_eq' rfl
  have hb : IsIntegral A (algebraMap B L b) :=
    (Algebra.IsIntegral.isIntegral (R := A) b).map (IsScalarTower.toAlgHom A B L)
  exact (Valuation.valuationSubring.integers Q.v).isIntegral_iff_v_le_one.mp hb.tower_top

section Dedekind

variable [IsDedekindDomain B] [IsFractionRing B L] [Algebra E B] [IsScalarTower E B L]

/-- A height-one prime of a Dedekind algebra determines a normalized place of its fraction field. -/
noncomputable def ofHeightOnePrime (p : HeightOneSpectrum B) : Place E L where
  v := p.valuation L
  surjective := p.valuation_surjective L
  trivial_on a ha := Valuation.IsTrivialOn.eq_one (v := p.valuation L) a ha

/-- Every ring element is regular at the place of a height-one prime. -/
theorem ofHeightOnePrime_v_le_one (p : HeightOneSpectrum B) (b : B) :
    (ofHeightOnePrime (E := E) (L := L) p).v (algebraMap B L b) ≤ 1 :=
  p.valuation_le_one b

/-- The prime of the adic place is its center on the Dedekind domain. -/
@[simp] theorem centerIdeal_ofHeightOnePrime (p : HeightOneSpectrum B) :
    (ofHeightOnePrime (E := E) (L := L) p).centerIdeal (ofHeightOnePrime_v_le_one p) = p.asIdeal :=
  Ideal.ext fun b => (mem_centerIdeal_iff _ _ b).trans (p.valuation_lt_one_iff_mem b)

private theorem localization_valuationSubringAtPrime (p : HeightOneSpectrum B) :
    IsLocalization p.asIdeal.primeCompl (p.valuationSubringAtPrime L) := inferInstance

/-- A place with a nonzero center on a Dedekind domain is the adic place of that center. -/
theorem ofHeightOnePrime_centerIdeal_eq (Q : Place E L)
    (h : ∀ b : B, Q.v (algebraMap B L b) ≤ 1) (hne : Q.centerIdeal h ≠ ⊥) :
    ofHeightOnePrime (⟨Q.centerIdeal h, inferInstance, hne⟩ : HeightOneSpectrum B) = Q := by
  let p : HeightOneSpectrum B := ⟨Q.centerIdeal h, inferInstance, hne⟩
  refine Place.eq_of_le (P := ofHeightOnePrime p) (Q := Q) fun x hx => ?_
  -- `x` is regular at the adic place, so `x = a / s` with `s` outside the center of `Q`
  have hx' : x ∈ p.valuationSubringAtPrime L := by
    rw [p.valuationSubringAtPrime_eq_valuationSubring]
    exact hx
  let V := p.valuationSubringAtPrime L
  have : IsLocalization p.asIdeal.primeCompl V := localization_valuationSubringAtPrime p
  obtain ⟨a, s, hs⟩ := IsLocalization.exists_mk'_eq p.asIdeal.primeCompl (⟨x, hx'⟩ : V)
  have hmul : x * algebraMap B L (s : B) = algebraMap B L a := by
    have hspec := IsLocalization.mk'_spec (S := V) a s
    rw [hs] at hspec
    exact congrArg (fun z : V => (z : L)) hspec
  have hs1 : Q.v (algebraMap B L (s : B)) = 1 :=
    le_antisymm (h s) (le_of_not_gt fun hlt =>
      s.property ((Q.mem_centerIdeal_iff h s).mpr hlt))
  have hv := congrArg Q.v hmul
  rw [map_mul, hs1, mul_one] at hv
  exact hv.le.trans (h a)

/-- The residue dimension of the place of a height-one prime is that of the prime quotient. -/
theorem deg_ofHeightOnePrime (p : HeightOneSpectrum B) :
    (ofHeightOnePrime (E := E) (L := L) p).deg = Module.finrank E (B ⧸ p.asIdeal) := by
  let Q := ofHeightOnePrime (E := E) (L := L) p
  let : Valuation.IsTrivialOn E Q.v := ⟨Q.trivial_on⟩
  let V := p.valuationSubringAtPrime L
  let O := Q.v.valuationSubring
  let R := Localization.AtPrime p.asIdeal
  let e : V ≃+* O := RingEquiv.subringCongr
    (congrArg ValuationSubring.toSubring (p.valuationSubringAtPrime_eq_valuationSubring (K := L)))
  let : Algebra B O := (e.toRingHom.comp (algebraMap B V)).toAlgebra
  let e' : V ≃ₐ[B] O := AlgEquiv.ofRingEquiv (f := e) fun _ => rfl
  have : IsLocalization p.asIdeal.primeCompl V := localization_valuationSubringAtPrime p
  have : IsLocalization p.asIdeal.primeCompl O :=
    IsLocalization.isLocalization_of_algEquiv _ e'
  have : IsScalarTower E B O := .of_algebraMap_eq fun a => by
    apply Subtype.ext
    exact IsScalarTower.algebraMap_apply E B L a
  let eLoc : R ≃ₐ[E] O := (IsLocalization.algEquiv p.asIdeal.primeCompl R O).restrictScalars E
  let eResidue := IsLocalRing.ResidueField.mapAlgEquiv eLoc
  let eQuot := AlgEquiv.ofBijective
    (IsScalarTower.toAlgHom E (B ⧸ p.asIdeal) p.asIdeal.ResidueField)
    p.asIdeal.bijective_algebraMap_quotient_residueField
  exact Q.residueLinearEquiv.finrank_eq.trans
    (eResidue.toLinearEquiv.symm.finrank_eq.trans eQuot.toLinearEquiv.symm.finrank_eq)

end Dedekind

/-- The valuation subring of a normalized place is a discrete valuation ring. -/
instance isDiscreteValuationRing_valuationSubring (Q : Place E L) :
    IsDiscreteValuationRing Q.v.valuationSubring := by
  obtain ⟨x, hx⟩ := Q.surjective (WithZero.exp (-1))
  have : Q.v.IsNontrivial := ⟨⟨x, by simp [hx], by simp [hx]⟩⟩
  infer_instance

/-- The adic valuation of a place's own valuation ring is the original normalized valuation. -/
theorem valuation_maximalIdeal_valuationSubring (Q : Place E L) :
    (IsDiscreteValuationRing.maximalIdeal Q.v.valuationSubring).valuation L = Q.v := by
  let : Valuation.IsTrivialOn E Q.v := ⟨Q.trivial_on⟩
  let O := Q.v.valuationSubring
  let h (a : O) : Q.v (algebraMap O L a) ≤ 1 := a.property
  let p := IsDiscreteValuationRing.maximalIdeal Q.v.valuationSubring
  have hp : Q.centerIdeal h = p.asIdeal :=
    Ideal.ext fun a => (Q.mem_centerIdeal_iff h a).trans
      (Valuation.mem_maximalIdeal_iff L Q.v).symm
  have hn : Q.centerIdeal h ≠ ⊥ := hp ▸ p.ne_bot
  have hadic := Q.ofHeightOnePrime_centerIdeal_eq h hn
  have he : (⟨Q.centerIdeal h, inferInstance, hn⟩ : HeightOneSpectrum O) = p :=
    HeightOneSpectrum.ext hp
  rw [he] at hadic
  exact congrArg Place.v hadic

end MaximalLinearCombinations.Weil.Place
