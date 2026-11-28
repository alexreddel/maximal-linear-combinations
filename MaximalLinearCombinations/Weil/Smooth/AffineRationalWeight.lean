module

public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.Ideal.MonicSpan
public import Mathlib.RingTheory.AdjoinRoot

import Mathlib.FieldTheory.Finite.Extension

/-!
# The affine prime spectrum of the rational field

The height-one primes in the polynomial ring over a field correspond to
monic irreducible polynomials. The sum of their residue degrees over those
whose degree divides `n` equals the degree of `X ^ (q ^ n) - X`, where `q`
is the cardinality of the coefficient field.
-/

@[expose] public section

open Polynomial IsDedekindDomain UniqueFactorizationMonoid

namespace MaximalLinearCombinations.Weil

variable (E : Type*) [Field E]

/-- A monic irreducible polynomial corresponds to the principal prime it generates. -/
noncomputable def monicIrreducibleEquivHeightOne :
    {f : Polynomial E // f.Monic ∧ Irreducible f} ≃ HeightOneSpectrum (Polynomial E) := by
  classical
  let toPrime (f : {f : Polynomial E // f.Monic ∧ Irreducible f}) :
      HeightOneSpectrum (Polynomial E) :=
    { asIdeal := Ideal.span {f.val}
      isPrime := (Ideal.span_singleton_prime f.property.2.ne_zero).mpr f.property.2.prime
      ne_bot := fun heq =>
        f.property.2.ne_zero (Ideal.span_singleton_eq_bot.mp heq) }
  refine Equiv.ofBijective toPrime ⟨?_, ?_⟩
  · intro f g heq
    have hspan : Ideal.span {f.val} = Ideal.span {g.val} :=
      congrArg HeightOneSpectrum.asIdeal heq
    have hassoc := Ideal.span_singleton_eq_span_singleton.mp hspan
    exact Subtype.ext (hassoc.eq_of_normalized f.property.1.normalize_eq_self
      g.property.1.normalize_eq_self)
  · intro q
    obtain ⟨f, hf, hspan⟩ := exists_monic_span q.asIdeal q.ne_bot
    have hp : (Ideal.span {f}).IsPrime := hspan ▸ q.isPrime
    have hprime : Prime f := (Ideal.span_singleton_prime hf.ne_zero).mp hp
    exact ⟨⟨f, hf, hprime.irreducible⟩, HeightOneSpectrum.ext hspan.symm⟩

@[simp]
theorem monicIrreducibleEquivHeightOne_asIdeal
    (f : {f : Polynomial E // f.Monic ∧ Irreducible f}) :
    (monicIrreducibleEquivHeightOne E f).asIdeal = Ideal.span {f.val} := rfl

@[simp]
theorem finrank_quotient_monicIrreducibleEquivHeightOne
    (f : {f : Polynomial E // f.Monic ∧ Irreducible f}) :
    Module.finrank E (Polynomial E ⧸ (monicIrreducibleEquivHeightOne E f).asIdeal) =
      f.val.natDegree := by
  rw [monicIrreducibleEquivHeightOne_asIdeal, finrank_quotient_span_eq_natDegree]

/-- The finite list of monic irreducibles of degree dividing `n` gives the corresponding
affine primes, with the same total residue degree. -/
theorem exists_finset_affinePrimes_of_monicIrreducibleFinset (n : ℕ)
    (s : Finset (Polynomial E)) (hs : ∀ f : Polynomial E,
      f ∈ s ↔ f.Monic ∧ Irreducible f ∧ f.natDegree ∣ n) :
    ∃ t : Finset (HeightOneSpectrum (Polynomial E)),
      (∀ q : HeightOneSpectrum (Polynomial E),
        q ∈ t ↔ Module.finrank E (Polynomial E ⧸ q.asIdeal) ∣ n) ∧
      (∑ q ∈ t, Module.finrank E (Polynomial E ⧸ q.asIdeal)) =
        ∑ f ∈ s, f.natDegree := by
  classical
  let e := monicIrreducibleEquivHeightOne E
  let u := s.subtype fun f => f.Monic ∧ Irreducible f
  refine ⟨u.map e.toEmbedding, ?_, ?_⟩
  · intro q
    rw [Finset.mem_map_equiv, Finset.mem_subtype, hs]
    have hdeg := finrank_quotient_monicIrreducibleEquivHeightOne E (e.symm q)
    rw [e.apply_symm_apply] at hdeg
    rw [hdeg]
    exact ⟨fun h => h.2.2, fun h => ⟨(e.symm q).property.1, (e.symm q).property.2, h⟩⟩
  · rw [Finset.sum_map]
    calc
      _ = ∑ f ∈ u, f.val.natDegree :=
        Finset.sum_congr rfl fun f _ => finrank_quotient_monicIrreducibleEquivHeightOne E f
      _ = ∑ f ∈ s, f.natDegree := by
        have hu : u.map (Function.Embedding.subtype _) = s :=
          Finset.subtype_map_of_mem fun f hf => ⟨(hs f).mp hf |>.1, (hs f).mp hf |>.2.1⟩
        rw [← hu, Finset.sum_map]
        rfl

/-- The monic irreducibles of degree dividing `n` have total degree `q ^ n`. -/
theorem exists_finset_monicIrreducibles_deg_dvd [Fintype E] {n : ℕ} (hn : 0 < n) :
    ∃ s : Finset (Polynomial E),
      (∀ f : Polynomial E, f ∈ s ↔ f.Monic ∧ Irreducible f ∧ f.natDegree ∣ n) ∧
      (∑ f ∈ s, f.natDegree) = Fintype.card E ^ n := by
  classical
  let z : Polynomial E := X ^ Fintype.card E ^ n - X
  have hpow : 1 < Fintype.card E ^ n := Nat.one_lt_pow hn.ne' Fintype.one_lt_card
  have hz : z ≠ 0 := X_pow_sub_X_ne_zero hpow
  have hsep : z.Separable := by
    obtain ⟨p, hp⟩ := CharP.exists E
    have : CharP E p := hp
    have hpdiv : p ∣ Fintype.card E ^ n :=
      (CharP.cast_eq_zero_iff E p _).mp
        (by rw [Nat.cast_pow, FiniteField.cast_card_eq_zero, zero_pow hn.ne'])
    exact galois_poly_separable p _ hpdiv
  let s : Finset (Polynomial E) := ⟨normalizedFactors z,
    (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hz).mp hsep.squarefree⟩
  refine ⟨s, ?_, ?_⟩
  · intro f
    change f ∈ normalizedFactors z ↔ _
    rw [Polynomial.mem_normalizedFactors_iff hz]
    constructor
    · rintro ⟨hi, hm, hd⟩
      exact ⟨hm, hi, hi.natDegree_dvd_of_dvd_X_pow_card_pow_sub_X
        (by simpa only [z, Nat.card_eq_fintype_card] using hd)⟩
    · rintro ⟨hm, hi, hd⟩
      exact ⟨hi, hm, by simpa only [z, Nat.card_eq_fintype_card] using
        hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp hd⟩
  · change ((normalizedFactors z).map natDegree).sum = _
    exact (sum_natDegree_normalizedFactors z).trans (natDegree_X_pow_sub_X hpow)

/-- The affine primes whose residue degree divides `n` have total residue degree `q ^ n`. -/
theorem exists_finset_affinePrimes_deg_dvd [Fintype E] {n : ℕ} (hn : 0 < n) :
    ∃ t : Finset (HeightOneSpectrum (Polynomial E)),
      (∀ q : HeightOneSpectrum (Polynomial E),
        q ∈ t ↔ Module.finrank E (Polynomial E ⧸ q.asIdeal) ∣ n) ∧
      (∑ q ∈ t, Module.finrank E (Polynomial E ⧸ q.asIdeal)) = Fintype.card E ^ n := by
  obtain ⟨s, hs, hw⟩ := exists_finset_monicIrreducibles_deg_dvd E hn
  obtain ⟨t, ht, ht'⟩ := exists_finset_affinePrimes_of_monicIrreducibleFinset E n s hs
  exact ⟨t, ht, ht'.trans hw⟩

/-- The affine weighted count transports to any presentation of the polynomial ring,
including the algebra generated by a transcendental coordinate. -/
theorem exists_finset_affinePrimes_deg_dvd_of_algEquiv [Fintype E]
    {A : Type*} [CommRing A] [Algebra E A] (e : Polynomial E ≃ₐ[E] A)
    {n : ℕ} (hn : 0 < n) :
    ∃ s : Finset (HeightOneSpectrum A),
      (∀ q : HeightOneSpectrum A, q ∈ s ↔ Module.finrank E (A ⧸ q.asIdeal) ∣ n) ∧
      (∑ q ∈ s, Module.finrank E (A ⧸ q.asIdeal)) = Fintype.card E ^ n := by
  classical
  let ep := HeightOneSpectrum.equivOfRingEquiv e.toRingEquiv
  have hdeg (q : HeightOneSpectrum (Polynomial E)) :
      Module.finrank E (A ⧸ (ep q).asIdeal) =
        Module.finrank E (Polynomial E ⧸ q.asIdeal) := by
    have heq : (ep q).asIdeal = q.asIdeal.map (e : Polynomial E →+* A) :=
      (Ideal.map_comap_of_equiv e.toRingEquiv).symm
    exact (Ideal.quotientEquivAlg q.asIdeal (ep q).asIdeal e heq).symm.toLinearEquiv.finrank_eq
  obtain ⟨t, ht, hw⟩ := exists_finset_affinePrimes_deg_dvd E hn
  refine ⟨t.map ep.toEmbedding, ?_, ?_⟩
  · intro q
    rw [Finset.mem_map_equiv, ht, ← hdeg, ep.apply_symm_apply]
  · rw [Finset.sum_map]
    simpa only [Equiv.toEmbedding_apply, hdeg] using hw

end MaximalLinearCombinations.Weil
