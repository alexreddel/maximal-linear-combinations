module

public import MaximalLinearCombinations.Weil.Smooth.PlaceCenter
import MaximalLinearCombinations.Weil.Smooth.AffineRationalWeight
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.RingTheory.Adjoin.Polynomial.Transcendental

/-!
# Weighted count on the affine chart of a rational function field

The residue degrees of the affine primes with degree dividing `n` sum to
`q ^ n`. The associated places are regular on the affine coordinate and
preserve these degrees. Removing a fixed exceptional set costs at most
its total degree.
-/

@[expose] public section

open IntermediateField IsDedekindDomain
open scoped algebraAdjoinAdjoin

namespace MaximalLinearCombinations.Weil

variable {E K : Type*} [Field E] [Fintype E] [Field K] [Algebra E K]

/-- Outside a fixed finite exceptional set, the good affine places of the rational
subfield account for at least `q ^ n` minus the total exceptional degree. -/
theorem exists_finset_affine_rational_places_avoiding {x : K} (hx : Transcendental E x)
    (bad : Finset (Place E E⟮x⟯)) {n : ℕ} (hn : 0 < n) :
    ∃ t : Finset (Place E E⟮x⟯),
      (∀ P ∈ t, P.v (AdjoinSimple.gen E x) ≤ 1 ∧ P.deg ∣ n ∧ P ∉ bad) ∧
        Fintype.card E ^ n ≤ (∑ P ∈ t, P.deg) + ∑ P ∈ bad, P.deg := by
  classical
  let A := Algebra.adjoin E {x}
  let F := E⟮x⟯
  let e : Polynomial E ≃ₐ[E] A := Polynomial.algEquivOfTranscendental E x hx
  have : IsPrincipalIdealRing A := IsPrincipalIdealRing.of_surjective e.toRingHom e.surjective
  let i : HeightOneSpectrum A ↪ Place E F :=
    ⟨Place.ofHeightOnePrime, by
      intro p q heq
      apply HeightOneSpectrum.ext
      ext a
      rw [← p.valuation_lt_one_iff_mem (K := F), ← q.valuation_lt_one_iff_mem (K := F)]
      change (Place.ofHeightOnePrime (E := E) (L := F) p).v (algebraMap A F a) < 1 ↔
        (Place.ofHeightOnePrime (E := E) (L := F) q).v (algebraMap A F a) < 1
      rw [heq]⟩
  have hdeg (p : HeightOneSpectrum A) :
      (i p).deg = Module.finrank E (A ⧸ p.asIdeal) :=
    Place.deg_ofHeightOnePrime p
  obtain ⟨s, hs, hw⟩ := exists_finset_affinePrimes_deg_dvd_of_algEquiv E e hn
  let t := s.map i
  have hwt : ∑ P ∈ t, P.deg = Fintype.card E ^ n := by
    change ∑ P ∈ s.map i, P.deg = _
    rw [Finset.sum_map]
    simpa only [hdeg] using hw
  refine ⟨t \ bad, ?_, ?_⟩
  · intro P hP
    obtain ⟨hPt, hPbad⟩ := Finset.mem_sdiff.mp hP
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hPt
    refine ⟨?_, by rw [hdeg]; exact (hs p).mp hp, hPbad⟩
    exact Place.ofHeightOnePrime_v_le_one p
      (⟨x, Algebra.self_mem_adjoin_singleton E x⟩ : A)
  · have hbad : ∑ P ∈ t ∩ bad, P.deg ≤ ∑ P ∈ bad, P.deg :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun _ _ _ => Nat.zero_le _
    calc
      Fintype.card E ^ n = ∑ P ∈ t, P.deg := hwt.symm
      _ = (∑ P ∈ t ∩ bad, P.deg) + ∑ P ∈ t \ bad, P.deg :=
        (Finset.sum_inter_add_sum_sdiff t bad Place.deg).symm
      _ ≤ (∑ P ∈ bad, P.deg) + ∑ P ∈ t \ bad, P.deg := Nat.add_le_add_right hbad _
      _ = _ := add_comm _ _

end MaximalLinearCombinations.Weil
