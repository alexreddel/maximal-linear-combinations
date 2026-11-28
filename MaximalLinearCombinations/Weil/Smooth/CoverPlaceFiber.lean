module

public import MaximalLinearCombinations.Weil.Smooth.CoverLowerBound
public import MaximalLinearCombinations.Weil.Smooth.NormalizedCoordinateChart
public import MaximalLinearCombinations.Weil.Smooth.PlaceRestriction
public import MaximalLinearCombinations.Weil.Smooth.TwistedPrimeFiber
public import MaximalLinearCombinations.Weil.Smooth.UnramifiedValuation
import MaximalLinearCombinations.Weil.Smooth.GaloisFiberWeight
import MaximalLinearCombinations.Weil.Smooth.TwistFrobeniusLocalization
import Mathlib.RingTheory.Invariant.Galois

/-!
# Places in an unramified fiber of a cover

On compatible Dedekind chart rings, the places above a base place are the
height-one primes above its center. The residue congruence defining a
Frobenius substitution is equivalent to the congruence on the corresponding
valuation ring used in the twisted point estimate.
-/

@[expose] public section

open IsDedekindDomain

namespace MaximalLinearCombinations.Weil

variable {E A B K L : Type*} [Field E] [CommRing A] [CommRing B] [Field K] [Field L]
  [Algebra E A] [Algebra E B] [Algebra E K] [Algebra E L]
  [Algebra A K] [Algebra B L] [Algebra K L] [Algebra A B] [Algebra A L]
  [IsScalarTower E A K] [IsScalarTower E B L] [IsScalarTower E K L]
  [IsScalarTower A K L] [IsScalarTower A B L]
  [IsDedekindDomain A] [IsDedekindDomain B] [IsFractionRing A K] [IsFractionRing B L]

/-- A prime above a height-one prime in an injective ring extension has height one. -/
def heightOnePrimeOver [FaithfulSMul A B] (p : HeightOneSpectrum A)
    (q : p.asIdeal.primesOver B) : HeightOneSpectrum B := by
  have : q.1.LiesOver p.asIdeal := q.2.2
  exact ⟨q.1, q.2.1, Ideal.ne_bot_of_liesOver_of_ne_bot p.ne_bot q.1⟩

section PlaceEquiv

variable [Module.IsTorsionFree A B] [Module.Finite A B] [Algebra.IsAlgebraic K L]

/-- The primes above an unramified base prime are the places above its adic place. -/
noncomputable def unramifiedPrimePlacesEquiv (hK : IsFunctionField E K) (p : HeightOneSpectrum A)
    (hunram : ∀ q : p.asIdeal.primesOver B, Algebra.IsUnramifiedAt A q.1) :
    p.asIdeal.primesOver B ≃
      {Q : Place E L // Q.restrict hK = Place.ofHeightOnePrime p} := by
  let placeOfPrime (q : p.asIdeal.primesOver B) : Place E L :=
    Place.ofHeightOnePrime (heightOnePrimeOver p q)
  let f (q : p.asIdeal.primesOver B) :
      {Q : Place E L // Q.restrict hK = Place.ofHeightOnePrime p} := by
    let q' := heightOnePrimeOver p q
    have : q'.asIdeal.LiesOver p.asIdeal := q.2.2
    have : Algebra.IsUnramifiedAt A q'.asIdeal := hunram q
    have hv := adicValuation_comap_eq_of_unramified (K := K) (L := L) p q'
    refine ⟨placeOfPrime q, ?_⟩
    symm
    apply Place.eq_restrict_of_v_le_one_iff (placeOfPrime q) hK
    intro x
    change p.valuation K x ≤ 1 ↔ (q'.valuation L).comap
      (algebraMap K L) x ≤ 1
    rw [hv]
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro q₁ q₂ heq
    apply Subtype.ext
    apply Ideal.ext
    intro b
    change b ∈ (heightOnePrimeOver p q₁).asIdeal ↔ b ∈ (heightOnePrimeOver p q₂).asIdeal
    rw [← (heightOnePrimeOver p q₁).valuation_lt_one_iff_mem (K := L),
      ← (heightOnePrimeOver p q₂).valuation_lt_one_iff_mem (K := L)]
    change (f q₁).val.v (algebraMap B L b) < 1 ↔ (f q₂).val.v (algebraMap B L b) < 1
    rw [heq]
  · intro Q
    have ha (a : A) : Q.val.v (algebraMap A L a) ≤ 1 := by
      rw [IsScalarTower.algebraMap_apply A K L, ← Q.val.restrict_v_le_one_iff hK, Q.property]
      exact Place.ofHeightOnePrime_v_le_one p a
    let hb : ∀ b : B, Q.val.v (algebraMap B L b) ≤ 1 :=
      Q.val.v_algebraMap_le_one_of_isIntegral ha
    let q := Q.val.centerIdeal hb
    have hq : q.LiesOver p.asIdeal := by
      constructor
      apply Ideal.ext
      intro a
      change a ∈ p.asIdeal ↔ algebraMap A B a ∈ Q.val.centerIdeal hb
      rw [Place.mem_centerIdeal_iff, ← IsScalarTower.algebraMap_apply A B L,
        IsScalarTower.algebraMap_apply A K L, ← Q.val.restrict_v_lt_one_iff hK, Q.property]
      exact (p.valuation_lt_one_iff_mem (K := K) a).symm
    let over : p.asIdeal.primesOver B := ⟨q, inferInstance, hq⟩
    refine ⟨over, Subtype.ext ?_⟩
    change placeOfPrime over = Q.val
    exact Q.val.ofHeightOnePrime_centerIdeal_eq hb (centerIdeal_ne_bot_of_fraction_field Q.val hb)

/-- The equivalence of an unramified fiber preserves degrees over the constant field. -/
theorem deg_unramifiedPrimePlacesEquiv (hK : IsFunctionField E K) (p : HeightOneSpectrum A)
    (hunram : ∀ q : p.asIdeal.primesOver B, Algebra.IsUnramifiedAt A q.1)
    (q : p.asIdeal.primesOver B) :
    (unramifiedPrimePlacesEquiv (L := L) hK p hunram q).val.deg = Module.finrank E (B ⧸ q.1) :=
  Place.deg_ofHeightOnePrime (heightOnePrimeOver p q)

end PlaceEquiv

omit [Algebra E A] [Algebra A L] [IsScalarTower A B L] [IsDedekindDomain A] in
/-- On a Dedekind chart, the prime congruence is equivalent to the valuation congruence
at the adic place. -/
theorem isFrobeniusPowerAt_iff_mem_twistedPlaces [Fintype E] (q : HeightOneSpectrum B)
    (σB : B ≃ₐ[A] B) (σL : L ≃ₐ[E] L)
    (hσ : ∀ b : B, σL (algebraMap B L b) = algebraMap B L (σB b)) (n : ℕ) :
    IsFrobeniusPowerAt E q.asIdeal σB n ↔ Place.ofHeightOnePrime q ∈ twistedPlaces σL n := by
  constructor
  · intro h x hx
    exact adicValuation_ringHom_sub_pow_lt_one_of_residue_congr q σB.toRingHom σL.toRingHom
      hσ (Fintype.card E ^ n) (fun b => by simpa [Nat.card_eq_fintype_card] using h b) hx
  · intro h b
    have hv := h (algebraMap B L b) (q.valuation_le_one (K := L) b)
    change q.valuation L
      (σL (algebraMap B L b) - (algebraMap B L b) ^ (Fintype.card E ^ n)) < 1 at hv
    rw [hσ, ← map_pow, ← map_sub, q.valuation_lt_one_iff_mem (K := L)] at hv
    simpa [IsFrobeniusPowerAt, Nat.card_eq_fintype_card, map_pow] using
      (Ideal.Quotient.eq.mpr hv : Ideal.Quotient.mk q.asIdeal (σB b) =
        Ideal.Quotient.mk q.asIdeal (b ^ (Fintype.card E ^ n)))

section FiberSum

variable [Fintype E] [Module.IsTorsionFree A B] [Module.Finite A B] [Module.Flat A B]
  [IsScalarTower E A B] [FiniteDimensional K L] [IsGalois K L] [IsIntegralClosure B A L]

open Classical in
/-- The twisted degree weights above an unramified place of degree dividing `n` sum to
its degree times the number of field automorphisms over the base. -/
theorem sum_twisted_place_fiber (hK : IsFunctionField E K) (hL : IsFunctionField E L)
    (p : HeightOneSpectrum A) {n : ℕ}
    (hunram : ∀ q : p.asIdeal.primesOver B, Algebra.IsUnramifiedAt A q.1)
    (hd : (Place.ofHeightOnePrime p : Place E K).deg ∣ n) :
    (∑ σ : L ≃ₐ[K] L, ∑ᶠ Q ∈ {Q : Place E L |
        Q.restrict hK = Place.ofHeightOnePrime p ∧ Q ∈ twistedPlaces (σ.restrictScalars E) n},
        Q.deg) = Fintype.card (L ≃ₐ[K] L) * (Place.ofHeightOnePrime p : Place E K).deg := by
  let e := unramifiedPrimePlacesEquiv (L := L) hK p hunram
  let emb : p.asIdeal.primesOver B ↪ Place E L :=
    e.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  let T : Finset (Place E L) := Finset.univ.map emb
  have hT (Q : Place E L) : Q ∈ T ↔ Q.restrict hK = Place.ofHeightOnePrime p := by
    constructor
    · intro hQ
      obtain ⟨q, _, rfl⟩ := Finset.mem_map.mp hQ
      exact (e q).property
    · intro hQ
      obtain ⟨q, hq⟩ := e.surjective ⟨Q, hQ⟩
      exact Finset.mem_map.mpr ⟨q, Finset.mem_univ q, congrArg Subtype.val hq⟩
  let g := galRestrict A K L B
  let : Fintype (B ≃ₐ[A] B) := Fintype.ofEquiv _ g.toEquiv
  have hG : IsGaloisGroup (B ≃ₐ[A] B) A B :=
    ⟨inferInstance, inferInstance, Algebra.isInvariant_of_isGalois' A K L B⟩
  have hσ (σ : L ≃ₐ[K] L) : (∑ᶠ Q ∈ {Q : Place E L |
        Q.restrict hK = Place.ofHeightOnePrime p ∧ Q ∈ twistedPlaces (σ.restrictScalars E) n},
        Q.deg) = ∑ q : p.asIdeal.primesOver B,
          if IsFrobeniusPowerAt E q.1 (g σ) n then Module.finrank E (B ⧸ q.1) else 0 := by
    have hs : {Q : Place E L | Q.restrict hK = Place.ofHeightOnePrime p ∧
          Q ∈ twistedPlaces (σ.restrictScalars E) n} =
        ↑(T.filter (· ∈ twistedPlaces (σ.restrictScalars E) n)) := by
      ext Q
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, hT]
    rw [hs, finsum_mem_coe_finset, Finset.sum_filter]
    dsimp only [T]
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun q _ => ?_
    change (if (e q).val ∈ twistedPlaces (σ.restrictScalars E) n then (e q).val.deg else 0) = _
    rw [deg_unramifiedPrimePlacesEquiv (L := L) hK p hunram q]
    have hc := isFrobeniusPowerAt_iff_mem_twistedPlaces (heightOnePrimeOver p q) (g σ)
      (σ.restrictScalars E) (fun b => (algebraMap_galRestrict_apply A σ b).symm) n
    exact if_congr hc.symm rfl rfl
  have hres (q : p.asIdeal.primesOver B) : Finite (B ⧸ q.1) := by
    have : Module.Finite E (B ⧸ q.1) := Module.finite_of_finrank_pos (by
      rw [← deg_unramifiedPrimePlacesEquiv (L := L) hK p hunram q]
      exact (e q).val.deg_pos hL)
    exact Module.finite_of_finite E
  have he (q : p.asIdeal.primesOver B) : q.1.ramificationIdx A = 1 := by
    have : q.1.LiesOver p.asIdeal := q.2.2
    have : Algebra.IsUnramifiedAt A q.1 := hunram q
    exact Ideal.ramificationIdx_eq_one _ _
  rw [Place.deg_ofHeightOnePrime p] at hd ⊢
  simp_rw [hσ]
  calc
    _ = ∑ τ : B ≃ₐ[A] B, ∑ q : p.asIdeal.primesOver B,
        if IsFrobeniusPowerAt E q.1 τ n then Module.finrank E (B ⧸ q.1) else 0 :=
      Fintype.sum_equiv g.toEquiv _ _ fun _ => rfl
    _ = _ := by
      rw [sum_twisted_prime_fiber p.asIdeal hres hunram hd (fun q => Module.finrank E (B ⧸ q.1)),
        sum_finrank_quotient_eq_mul_card_of_unramified (G := B ≃ₐ[A] B) p.asIdeal he,
        ← Nat.card_congr g.toEquiv, Nat.card_eq_fintype_card, Nat.mul_comm]

end FiberSum

end MaximalLinearCombinations.Weil
