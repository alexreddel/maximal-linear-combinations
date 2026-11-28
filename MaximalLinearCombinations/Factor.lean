module

public import MaximalLinearCombinations.Conjugation
public import MaximalLinearCombinations.Defs
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic

/-!
# An irreducible factor through a point

If a nonzero form over `k` of positive degree `d` is not geometrically irreducible and vanishes
at a point `P` with coordinates in the algebraic closure, then over the algebraic closure it has
an irreducible factor of degree less than `d` that vanishes at `P`.  All the constructions start
from this factor.
-/

@[expose] public section

open MvPolynomial

namespace MaximalLinearCombinations

variable {ι : Type*}

/-- A nonzero form of degree one over a field is irreducible. -/
theorem irreducible_of_isHomogeneous_one {ι K : Type*} [Field K] {L : MvPolynomial ι K}
    (hL : L.IsHomogeneous 1) (hL0 : L ≠ 0) : Irreducible L := by
  refine irreducible_of_totalDegree_eq_one (hL.totalDegree hL0) fun x hx => ?_
  obtain ⟨m, hm⟩ := ne_zero_iff.mp hL0
  exact isUnit_iff_ne_zero.mpr fun h0 => hm (by simpa [h0] using hx m)

/-- A nonzero polynomial over a field vanishing at a point has an irreducible factor vanishing
at that point. -/
theorem exists_irreducible_dvd_of_eval_eq_zero {K : Type*} [Field K] {A : MvPolynomial ι K}
    (hA0 : A ≠ 0) {P : ι → K} (hP : eval P A = 0) :
    ∃ G, Irreducible G ∧ G ∣ A ∧ eval P G = 0 := by
  obtain ⟨f, hf, hfA⟩ := WfDvdMonoid.exists_factors A hA0
  have h0 : eval P f.prod = 0 := (eval_eq_zero_iff_of_associated hfA P).mpr hP
  rw [map_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map] at h0
  obtain ⟨G, hGf, hG⟩ := h0
  exact ⟨G, hf G hGf, (Multiset.dvd_prod hGf).trans hfA.dvd, hG⟩

/-- A nonzero form of positive degree `d` over a field that is not irreducible is a product of two
forms of positive degrees adding up to `d`. -/
theorem exists_mul_of_not_irreducible {K : Type*} [Field K] {F : MvPolynomial ι K} {d : ℕ}
    (hF : F.IsHomogeneous d) (hF0 : F ≠ 0) (hd : d ≠ 0) (h : ¬Irreducible F) :
    ∃ A B, F = A * B ∧ A.IsHomogeneous A.totalDegree ∧ B.IsHomogeneous B.totalDegree ∧
      0 < A.totalDegree ∧ 0 < B.totalDegree ∧ A.totalDegree + B.totalDegree = d := by
  have hFunit : ¬IsUnit F := fun hu =>
    hd (hF.totalDegree hF0 ▸ (isUnit_iff_totalDegree_of_isReduced.mp hu).2)
  rw [irreducible_iff] at h
  push Not at h
  obtain ⟨A, B, rfl, hA, hB⟩ := h hFunit
  obtain ⟨hAh, hBh, hdeg⟩ := isHomogeneous_of_mul hF hF0
  exact ⟨A, B, rfl, hAh, hBh, totalDegree_pos_of_not_isUnit (left_ne_zero_of_mul hF0) hA,
    totalDegree_pos_of_not_isUnit (right_ne_zero_of_mul hF0) hB, hdeg⟩

/-- A nonzero cubic form over a field that is not irreducible has a linear factor. -/
theorem exists_linear_dvd_of_not_irreducible {K : Type*} [Field K] {F : MvPolynomial ι K}
    (hF : F.IsHomogeneous 3) (hF0 : F ≠ 0) (h : ¬Irreducible F) :
    ∃ L : MvPolynomial ι K, L.IsHomogeneous 1 ∧ L ≠ 0 ∧ L ∣ F := by
  obtain ⟨A, B, rfl, hAh, hBh, hA, hB, hdeg⟩ :=
    exists_mul_of_not_irreducible hF hF0 (by norm_num) h
  obtain h1 | h1 : A.totalDegree = 1 ∨ B.totalDegree = 1 := by omega
  · exact ⟨A, h1 ▸ hAh, left_ne_zero_of_mul hF0, dvd_mul_right A B⟩
  · exact ⟨B, h1 ▸ hBh, right_ne_zero_of_mul hF0, dvd_mul_left B A⟩

variable {k : Type*} [Field k]

/-- The value at a point of a polynomial over `k`, viewed over the algebraic closure. -/
theorem eval_map_algebraMap {K : Type*} [Field K] [Algebra k K] (P : ι → K)
    (F : MvPolynomial ι k) : eval P (map (algebraMap k K) F) = aeval P F := by
  rw [eval_map, aeval_def]

/-- If a nonzero form over `k` of positive degree `d` is not geometrically irreducible and
vanishes at a point `P` of the algebraic closure, then it has an irreducible factor over the
algebraic closure, of degree less than `d`, that vanishes at `P`. -/
theorem exists_irreducible_factor_of_not_geomIrreducible {F : MvPolynomial (Fin 3) k} {d : ℕ}
    (hF : F.IsHomogeneous d) (hF0 : F ≠ 0) (hd : d ≠ 0) (h : ¬GeomIrreducible F)
    {P : Fin 3 → AlgebraicClosure k} (hP : aeval P F = 0) :
    ∃ G : MvPolynomial (Fin 3) (AlgebraicClosure k), Irreducible G ∧
      G ∣ map (algebraMap k (AlgebraicClosure k)) F ∧ eval P G = 0 ∧ G.totalDegree < d := by
  have hFK0 : map (algebraMap k (AlgebraicClosure k)) F ≠ 0 :=
    (map_ne_zero_iff _ (map_injective _ (algebraMap k (AlgebraicClosure k)).injective)).mpr hF0
  obtain ⟨A, B, hAB, -, -, hA, hB, hdeg⟩ := exists_mul_of_not_irreducible (hF.map _) hFK0 hd h
  have hPAB : eval P (A * B) = 0 := by rw [← hAB, eval_map_algebraMap, hP]
  rw [map_mul, mul_eq_zero] at hPAB
  rw [hAB] at hFK0 ⊢
  -- one of the two factors vanishes at `P`; take an irreducible factor of it
  obtain ⟨C, hC0, hCF, hCd, hCP⟩ :
      ∃ C, C ≠ 0 ∧ C ∣ A * B ∧ C.totalDegree < d ∧ eval P C = 0 := by
    rcases hPAB with hPA | hPB
    · exact ⟨A, left_ne_zero_of_mul hFK0, dvd_mul_right A B, by omega, hPA⟩
    · exact ⟨B, right_ne_zero_of_mul hFK0, dvd_mul_left B A, by omega, hPB⟩
  obtain ⟨G, hG, hGC, hGP⟩ := exists_irreducible_dvd_of_eval_eq_zero hC0 hCP
  exact ⟨G, hG, hGC.trans hCF, hGP, (totalDegree_le_of_dvd_of_isDomain hGC hC0).trans_lt hCd⟩

end MaximalLinearCombinations
