module

public import MaximalLinearCombinations.Weil.Singular.AffinePlaces
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.RingTheory.Ideal.Quotient.Noetherian
public import Mathlib.RingTheory.Localization.Submodule
public import Mathlib.RingTheory.Polynomial.Basic

/-!
# A nonsingular affine point has a discrete valuation ring

At a point where one partial derivative is nonzero, the other coordinate difference
generates the maximal ideal of the local ring. For a domain this makes the local ring
a DVR.
-/

@[expose] public section

open MvPolynomial

namespace MaximalLinearCombinations.Weil.AffinePoint

variable {E : Type*} [Field E]

private theorem exists_expansion_zero_one (a : Fin 2 → E) (g : MvPolynomial (Fin 2) E) :
    ∃ u v : MvPolynomial (Fin 2) E,
      g = C (MvPolynomial.eval a g) + (X 0 - C (a 0)) * u + (X 1 - C (a 1)) * v := by
  induction g using MvPolynomial.induction_on with
  | C c => exact ⟨0, 0, by simp⟩
  | add g h hg hh =>
    obtain ⟨u, v, hg⟩ := hg
    obtain ⟨u', v', hh⟩ := hh
    refine ⟨u + u', v + v', ?_⟩
    simp only [map_add]
    linear_combination hg + hh
  | mul_X g n hg =>
    obtain ⟨u, v, hg⟩ := hg
    fin_cases n
    · change ∃ u v, g * X 0 = C (MvPolynomial.eval a (g * X 0)) +
        (X 0 - C (a 0)) * u + (X 1 - C (a 1)) * v
      refine ⟨u * X 0 + C (MvPolynomial.eval a g), v * X 0, ?_⟩
      simp only [map_mul, eval_X, Fin.isValue]
      linear_combination X 0 * hg
    · change ∃ u v, g * X 1 = C (MvPolynomial.eval a (g * X 1)) +
        (X 0 - C (a 0)) * u + (X 1 - C (a 1)) * v
      refine ⟨u * X 1, v * X 1 + C (MvPolynomial.eval a g), ?_⟩
      simp only [map_mul, eval_X, Fin.isValue]
      linear_combination X 1 * hg

private theorem exists_expansion (a : Fin 2 → E) (g : MvPolynomial (Fin 2) E)
    {i j : Fin 2} (hij : i ≠ j) : ∃ u v : MvPolynomial (Fin 2) E,
      g = C (MvPolynomial.eval a g) + (X i - C (a i)) * u + (X j - C (a j)) * v := by
  obtain ⟨u, v, h⟩ := exists_expansion_zero_one a g
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact ⟨u, v, h⟩
  · refine ⟨v, u, ?_⟩
    change g = C (MvPolynomial.eval a g) + (X 1 - C (a 1)) * v + (X 0 - C (a 0)) * u
    linear_combination h
  · exact (hij rfl).elim

/-- An affine point is nonsingular if a partial derivative of its equation is nonzero there. -/
def IsNonsingular {f : MvPolynomial (Fin 2) E} (p : AffinePoint f) : Prop :=
  ∃ j : Fin 2, MvPolynomial.eval ![p.val.1, p.val.2] (pderiv j f) ≠ 0

/-- Localizing an affine plane domain at a nonsingular rational point gives a DVR. -/
theorem isDiscreteValuationRing_of_isNonsingular {f : MvPolynomial (Fin 2) E}
    [IsDomain (AffineCoordinateRing f)] (p : AffinePoint f) (hp : p.IsNonsingular) :
    IsDiscreteValuationRing (Localization.AtPrime p.maximalIdeal) := by
  obtain ⟨j, hp⟩ := hp
  obtain ⟨i, hij⟩ := exists_ne j
  let a : Fin 2 → E := ![p.val.1, p.val.2]
  let e := MvPolynomial.eval a
  let x (n : Fin 2) : MvPolynomial (Fin 2) E := X n - C (a n)
  let A := Localization.AtPrime p.maximalIdeal
  let q : MvPolynomial (Fin 2) E →+* AffineCoordinateRing f := Ideal.Quotient.mk _
  let l : AffineCoordinateRing f →+* A := algebraMap _ _
  let r := l.comp q
  let J : Ideal A := Ideal.span {r (x i)}
  change e (pderiv j f) ≠ 0 at hp
  have hf : e f = 0 := p.property
  have hx (n : Fin 2) : e (x n) = 0 := by simp [e, x]
  have hr (g : MvPolynomial (Fin 2) E) : r g ∈ IsLocalRing.maximalIdeal A ↔ e g = 0 := by
    change l (q g) ∈ IsLocalRing.maximalIdeal A ↔ e g = 0
    rw [IsLocalization.AtPrime.to_map_mem_maximal_iff A p.maximalIdeal, mem_maximalIdeal]
    exact Iff.of_eq (congrArg (· = 0) (eval_mk p g))
  obtain ⟨u, v, huv⟩ := exists_expansion a f hij
  have hfv : f = x i * u + x j * v := by simpa [e, x, hf] using huv
  have hpd : e (pderiv j f) = e v := by
    rw [hfv]
    simp only [map_add, pderiv_mul, map_mul, hx, zero_mul, add_zero]
    simp [x, pderiv_X_of_ne hij, e]
  have hunit : IsUnit (r v) := by
    rw [← IsLocalRing.notMem_maximalIdeal, hr, ← hpd]
    exact hp
  have hi : r (x i) ∈ J := Ideal.mem_span_singleton_self _
  have hj : r (x j) ∈ J := by
    apply (J.mul_unit_mem_iff_mem hunit).mp
    have hqf : q f = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
    have hrf : r f = 0 := by change l (q f) = 0; rw [hqf, map_zero]
    have h := congrArg r hfv
    simp only [hrf, map_add, map_mul] at h
    rw [eq_neg_of_add_eq_zero_right h.symm]
    exact J.neg_mem (J.mul_mem_right _ hi)
  have hJ : IsLocalRing.maximalIdeal A = J := by
    apply le_antisymm
    · rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_le_iff_le_comap]
      intro b hb
      obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective b
      change r g ∈ J
      have hg : e g = 0 := (mem_maximalIdeal p _).mp hb
      obtain ⟨u, v, huv⟩ := exists_expansion a g hij
      have hgv : g = x i * u + x j * v := by simpa [e, x, hg] using huv
      rw [hgv, map_add, map_mul, map_mul]
      exact J.add_mem (J.mul_mem_right _ hi) (J.mul_mem_right _ hj)
    · exact (Ideal.span_singleton_le_iff_mem _).mpr ((hr _).mpr (hx i))
  have hπ : r (x i) ≠ 0 := by
    intro hπ
    have hq : q (x i) = 0 :=
      (IsLocalization.injective A p.maximalIdeal.primeCompl_le_nonZeroDivisors)
        (hπ.trans l.map_zero.symm)
    obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hq)
    have h' (k : Fin 2) := congrArg (fun w => e (pderiv k w)) hg
    have hgj := h' j
    simp only [pderiv_mul, map_add, map_mul, hf, zero_mul, add_zero] at hgj
    have hg0 : e g = 0 := (mul_eq_zero.mp ((by simpa [x, pderiv_X_of_ne hij, e] using hgj) :
      0 = e (pderiv j f) * e g).symm).resolve_left hp
    have hgi := h' i
    simp [x, hf, hg0, e] at hgi
  have hfield : ¬ IsField A := by
    rw [IsLocalRing.isField_iff_maximalIdeal_eq, hJ]
    exact Ideal.span_singleton_eq_bot.not.mpr hπ
  have hprincipal : (IsLocalRing.maximalIdeal A).IsPrincipal := ⟨⟨_, hJ⟩⟩
  exact ((IsDiscreteValuationRing.TFAE A hfield).out 5 1).mp hprincipal

/-- The nonsingular affine points of a plane domain inject into its degree-one places. -/
noncomputable def nonsingularDegreeOnePlacesEmbedding {f : MvPolynomial (Fin 2) E}
    [IsDomain (AffineCoordinateRing f)] : {p : AffinePoint f // p.IsNonsingular} ↪
      degreeOnePlaces E (FractionRing (AffineCoordinateRing f)) :=
  (Subtype.impEmbedding _ _ isDiscreteValuationRing_of_isNonsingular).trans
    degreeOnePlacesEmbedding

end MaximalLinearCombinations.Weil.AffinePoint
