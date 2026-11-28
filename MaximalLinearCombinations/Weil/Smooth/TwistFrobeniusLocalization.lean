module

public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation

import Mathlib.Tactic.Ring

/-!
# Frobenius congruences on the valuation ring

A Frobenius congruence on a Dedekind domain extends to every fraction
regular at the adic place. Such a fraction has a denominator outside
the prime, so both its denominator and the transformed denominator have
valuation one.
-/

@[expose] public section

namespace MaximalLinearCombinations.Weil

private theorem valuation_div_sub_div_lt_one {L Γ : Type*} [Field L]
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ)
    {a a' b b' : L} (ha : v (a - a') < 1) (hb : v (b - b') < 1)
    (ha' : v a' ≤ 1) (hvalb : v b = 1) (hvalb' : v b' = 1) :
    v (a / b - a' / b') < 1 := by
  have hb0 : b ≠ 0 := by
    rintro rfl
    simp at hvalb
  have hb'0 : b' ≠ 0 := by
    rintro rfl
    simp at hvalb'
  have hdiff : a / b - a' / b' =
      ((a - a') * b' + a' * (b' - b)) / (b * b') := by
    rw [div_sub_div _ _ hb0 hb'0]
    congr 1
    ring
  have hleft : v ((a - a') * b') < 1 := by
    simpa only [map_mul, hvalb', mul_one] using ha
  have hright : v (a' * (b' - b)) < 1 := by
    rw [map_mul, v.map_sub_swap b' b]
    exact mul_lt_of_le_one_of_lt ha' hb
  rw [hdiff, map_div₀, map_mul, hvalb, hvalb', one_mul, div_one]
  exact (v.map_add _ _).trans_lt (max_lt hleft hright)

open IsDedekindDomain.HeightOneSpectrum

variable {S L : Type*} [CommRing S] [IsDedekindDomain S]
  [Field L] [Algebra S L] [IsFractionRing S L]

private theorem exists_adic_regular_fraction (q : IsDedekindDomain.HeightOneSpectrum S)
    {x : L} (hx : q.valuation L x ≤ 1) :
    ∃ a b : S, x = algebraMap S L a / algebraMap S L b ∧
      q.valuation L (algebraMap S L b) = 1 := by
  let O := valuationSubringAtPrime L q
  have hxO : x ∈ O := by
    change x ∈ valuationSubringAtPrime L q
    rw [valuationSubringAtPrime_eq_valuationSubring]
    exact hx
  let y : O := ⟨x, hxO⟩
  obtain ⟨a, b, hrep⟩ := IsLocalization.exists_mk'_eq q.asIdeal.primeCompl y
  have hmul := IsLocalization.mk'_spec O a b
  rw [hrep] at hmul
  have hmulL : x * algebraMap S L (b : S) = algebraMap S L a := by
    have hcoe : algebraMap O L y = x := by
      rw [ValuationSubring.algebraMap_apply]
    simpa only [map_mul, ← IsScalarTower.algebraMap_apply S O L, hcoe] using
      congrArg (algebraMap O L) hmul
  have hb : q.valuation L (algebraMap S L (b : S)) = 1 :=
    (valuation_eq_one_iff_notMem (K := L) q).mpr b.property
  have hb0 : algebraMap S L (b : S) ≠ 0 := by
    intro h
    rw [h, map_zero] at hb
    exact zero_ne_one hb
  exact ⟨a, b, (eq_div_iff hb0).mpr hmulL, hb⟩

/-- A congruence with a power map modulo a height-one prime extends to the adic valuation ring. -/
theorem adicValuation_ringHom_sub_pow_lt_one_of_residue_congr
    (q : IsDedekindDomain.HeightOneSpectrum S) (σS : S →+* S) (σL : L →+* L)
    (hσ : ∀ b : S, σL (algebraMap S L b) = algebraMap S L (σS b))
    (N : ℕ) (hcongr : ∀ b : S, Ideal.Quotient.mk q.asIdeal (σS b) =
      (Ideal.Quotient.mk q.asIdeal b) ^ N)
    {x : L} (hx : q.valuation L x ≤ 1) : q.valuation L (σL x - x ^ N) < 1 := by
  let v := q.valuation L
  have hvcongr (b : S) : v (σL (algebraMap S L b) - (algebraMap S L b) ^ N) < 1 := by
    have hzero : Ideal.Quotient.mk q.asIdeal (σS b - b ^ N) = 0 := by
      rw [map_sub, map_pow, hcongr, sub_self]
    have hmem := Ideal.Quotient.eq_zero_iff_mem.mp hzero
    simpa only [v, map_sub, map_pow, hσ] using
      (valuation_lt_one_iff_mem (K := L) q _).mpr hmem
  obtain ⟨a, b, rfl, hb⟩ := exists_adic_regular_fraction q hx
  have hbN : v ((algebraMap S L b) ^ N) = 1 := by
    rw [map_pow, show v (algebraMap S L b) = 1 from hb, one_pow]
  have hbσ : v (σL (algebraMap S L b)) = 1 := by
    rw [← hbN]
    exact v.map_eq_of_sub_lt (by rw [hbN]; exact hvcongr b)
  have haN : v ((algebraMap S L a) ^ N) ≤ 1 := by
    rw [map_pow]
    exact pow_le_one' (valuation_le_one (K := L) q a) _
  rw [map_div₀, div_pow]
  exact valuation_div_sub_div_lt_one v (hvcongr a) (hvcongr b) haN hbσ hbN

end MaximalLinearCombinations.Weil
