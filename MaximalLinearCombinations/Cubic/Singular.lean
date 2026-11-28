module

public import MaximalLinearCombinations.Descent
public import MaximalLinearCombinations.Factor
public import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Geometrically reducible cubics over a finite field

Let `F` be a nonzero cubic form over a finite field `k` that is reducible over the algebraic
closure.  Then either `F` is divisible by a linear form over `k`, or every `k`-rational zero of
`F` is a singular point of `F`.

Indeed `F` has a linear factor `L` over the closure.  If Frobenius fixes `L` up to a unit, then
`L` is a line over `k`.  Otherwise `F` is, up to a unit, `L` times its conjugate times a third
line `M`; if Frobenius fixes `M` up to a unit, then `M` is a line over `k`; and if not, then at
every rational zero of `F` both `L` and its conjugate vanish, which makes that zero singular.
-/

@[expose] public section

open MvPolynomial

namespace MaximalLinearCombinations

variable {k : Type*} [Field k] [Finite k]

/-- If a linear form over the algebraic closure divides a form `F` over `k` and is fixed by
Frobenius up to a unit, then some nonzero linear form over `k` divides `F`. -/
theorem exists_rational_linear_factor {F : MvPolynomial (Fin 3) k}
    {L : MvPolynomial (Fin 3) (AlgebraicClosure k)} (hL : L.IsHomogeneous 1) (hL0 : L ≠ 0)
    (hLF : L ∣ map (algebraMap k (AlgebraicClosure k)) F)
    (hσ : Associated (polyConj (frob k (AlgebraicClosure k)) L) L) :
    ∃ L' : MvPolynomial (Fin 3) k, L'.IsHomogeneous 1 ∧ L' ≠ 0 ∧ L' ∣ F := by
  obtain ⟨L', hL'⟩ := exists_map_associated_of_polyConj_frob_associated hL0 hσ
  have hinj := map_injective (σ := Fin 3) _ (algebraMap k (AlgebraicClosure k)).injective
  have hL'0 : L' ≠ 0 := by
    rintro rfl
    rw [map_zero] at hL'
    exact hL0 (zero_dvd_iff.mp hL'.dvd)
  have hL'h : L'.IsHomogeneous 1 := by
    refine IsHomogeneous.of_map (algebraMap k (AlgebraicClosure k)).injective ?_
    obtain ⟨u, hu⟩ := hL'.symm
    obtain ⟨c, -, hc⟩ := isUnit_iff_eq_C_of_isReduced.mp u.isUnit
    rw [← hu, hc, mul_comm]
    exact hL.C_mul c
  obtain ⟨Q, hQ⟩ := hL'.dvd.trans hLF
  -- the cofactor is fixed by Frobenius, hence rational
  have hQσ : polyConj (frob k (AlgebraicClosure k)) Q = Q := by
    have h := congrArg (polyConj (frob k (AlgebraicClosure k))) hQ
    rw [polyConj_map_algebraMap, map_mul, polyConj_map_algebraMap, hQ] at h
    exact (mul_left_cancel₀ ((map_ne_zero_iff _ hinj).mpr hL'0) h).symm
  obtain ⟨Q', hQ'⟩ := exists_map_eq_of_polyConj_frob_eq hQσ
  exact ⟨L', hL'h, hL'0, Q', hinj (by rw [hQ, map_mul, hQ'])⟩

/-- **Geometrically reducible cubics.** A nonzero cubic form over a finite field that is
reducible over the algebraic closure is divisible by a linear form over the field, or is
singular at each of its rational zeros. -/
theorem linear_factor_or_singular {F : MvPolynomial (Fin 3) k} (hF : F.IsHomogeneous 3)
    (hF0 : F ≠ 0) (h : ¬GeomIrreducible F) :
    (∃ L : MvPolynomial (Fin 3) k, L.IsHomogeneous 1 ∧ L ≠ 0 ∧ L ∣ F) ∨
      ∀ p : Fin 3 → k, eval p F = 0 → ∀ j, eval p (pderiv j F) = 0 := by
  set K := AlgebraicClosure k
  set σ := frob k K
  set FK := map (algebraMap k K) F with hFK
  have hFK0 : FK ≠ 0 := (map_ne_zero_iff _ (map_injective _ (algebraMap k K).injective)).mpr hF0
  have hFKh : FK.IsHomogeneous 3 := hF.map _
  have hσFK : polyConj σ FK = FK := polyConj_map_algebraMap σ F
  obtain ⟨L, hLh, hL0, hLF⟩ := exists_linear_dvd_of_not_irreducible hFKh hFK0 h
  by_cases hσL : Associated (polyConj σ L) L
  · exact Or.inl (exists_rational_linear_factor hLh hL0 hLF hσL)
  -- `L` and its conjugate are distinct factors
  have hLirr : Irreducible L := irreducible_of_isHomogeneous_one hLh hL0
  have hσLirr : Irreducible (polyConj σ L) := irreducible_polyConj σ hLirr
  have hσLF : polyConj σ L ∣ FK := by
    have h' := map_dvd (polyConj (ι := Fin 3) σ) hLF
    rwa [hσFK] at h'
  have hrel : IsRelPrime L (polyConj σ L) :=
    hLirr.isRelPrime_iff_not_dvd.mpr fun hd => hσL (hLirr.associated_of_dvd hσLirr hd).symm
  obtain ⟨M, hM⟩ := hrel.mul_dvd hLF hσLF
  have hM0 : M ≠ 0 := right_ne_zero_of_mul (hM ▸ hFK0)
  have hLσL0 : L * polyConj σ L ≠ 0 := left_ne_zero_of_mul (hM ▸ hFK0)
  have hMh : M.IsHomogeneous 1 := by
    obtain ⟨-, hMh', hdeg⟩ := isHomogeneous_of_mul (hM ▸ hFKh) (hM ▸ hFK0)
    have hd2 : (L * polyConj σ L).totalDegree = 2 := by
      rw [totalDegree_mul_of_isDomain hL0 hσLirr.ne_zero, totalDegree_polyConj,
        hLh.totalDegree hL0]
    have : M.totalDegree = 1 := by omega
    exact this ▸ hMh'
  have hMirr : Irreducible M := irreducible_of_isHomogeneous_one hMh hM0
  have hMF : M ∣ FK := hM ▸ dvd_mul_left M _
  by_cases hσM : Associated (polyConj σ M) M
  · exact Or.inl (exists_rational_linear_factor hMh hM0 hMF hσM)
  -- every rational zero is singular
  refine Or.inr fun p hp j => ?_
  set pK : Fin 3 → K := fun i => algebraMap k K (p i) with hpK
  have hconj : ∀ G : MvPolynomial (Fin 3) K, eval pK (polyConj σ G) = 0 ↔ eval pK G = 0 := by
    intro G
    have h' := eval_polyConj σ pK G
    simp only [hpK, AlgEquiv.commutes] at h'
    rw [h', map_eq_zero]
  have hrat : ∀ G : MvPolynomial (Fin 3) k, eval pK (map (algebraMap k K) G) =
      algebraMap k K (eval p G) := fun G => by
    rw [eval_map, eval₂_comp]
    rfl
  have hFKp : eval pK FK = 0 := by rw [hFK, hrat, hp, map_zero]
  have hLp : eval pK L = 0 := by
    rw [hM, map_mul, map_mul, mul_eq_zero, mul_eq_zero] at hFKp
    rcases hFKp with (h1 | h1) | h1
    · exact h1
    · exact (hconj L).mp h1
    · have hσMp : eval pK (polyConj σ M) = 0 := (hconj M).mpr h1
      have hσMirr : Irreducible (polyConj σ M) := irreducible_polyConj σ hMirr
      have hσMF : polyConj σ M ∣ L * polyConj σ L * M := by
        have h' := map_dvd (polyConj (ι := Fin 3) σ) hMF
        rwa [hσFK, hM] at h'
      have hprime : Prime (polyConj σ M) := irreducible_iff_prime.mp hσMirr
      rcases hprime.dvd_or_dvd hσMF with h2 | h2
      · rcases hprime.dvd_or_dvd h2 with h3 | h3
        · exact (eval_eq_zero_iff_of_associated (hσMirr.associated_of_dvd hLirr h3) pK).mp hσMp
        · exact (hconj L).mp
            ((eval_eq_zero_iff_of_associated (hσMirr.associated_of_dvd hσLirr h3) pK).mp hσMp)
      · exact absurd (hσMirr.associated_of_dvd hMirr h2) hσM
  have hσLp : eval pK (polyConj σ L) = 0 := (hconj L).mpr hLp
  have hder : eval pK (pderiv j FK) = 0 := by
    rw [hM]
    simp only [pderiv_mul, map_add, map_mul, hLp, hσLp, zero_mul, mul_zero, add_zero]
  rw [hFK, pderiv_map, hrat] at hder
  exact (map_eq_zero _).mp hder

end MaximalLinearCombinations
