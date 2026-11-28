module

public import MaximalLinearCombinations.Factor
public import MaximalLinearCombinations.UpperBound
public import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# The affine equation of a homogeneous plane curve

Setting the last variable to one gives a polynomial in the other two variables. A
homogeneous irreducible polynomial gives either a unit (for the line at infinity) or an
irreducible affine equation of the same total degree.
-/

@[expose] public section

namespace MaximalLinearCombinations.Weil

open MvPolynomial

private noncomputable def dehomogenizeZero (R : Type*) [CommSemiring R] :
    MvPolynomial (Fin 3) R →+* MvPolynomial (Fin 2) R :=
  (Polynomial.evalRingHom 1).comp (finSuccEquiv R 2).toRingEquiv.toRingHom

/-- Set the last coordinate to one, retaining the other coordinates in order. -/
noncomputable def dehomogenize (R : Type*) [CommSemiring R] :
    MvPolynomial (Fin 3) R →+* MvPolynomial (Fin 2) R :=
  (Polynomial.evalRingHom 1).comp
    ((finSuccEquiv R 2).toRingEquiv.toRingHom.comp (rename (finRotate 3)).toRingHom)

section Semiring

variable {R S : Type*} [CommSemiring R] [CommSemiring S]

private theorem dehomogenizeZero_C (c : R) :
    dehomogenizeZero R (C c) = C c := by
  simp [dehomogenizeZero, finSuccEquiv_apply]

private theorem dehomogenizeZero_X_zero :
    dehomogenizeZero R (X 0) = 1 := by
  simp [dehomogenizeZero, finSuccEquiv_X_zero]

private theorem dehomogenizeZero_X_succ (i : Fin 2) :
    dehomogenizeZero R (X i.succ) = X i := by
  simp [dehomogenizeZero, finSuccEquiv_X_succ]

@[simp]
theorem dehomogenize_X_zero : dehomogenize R (X 0) = X 0 := by
  change dehomogenizeZero R (rename (finRotate 3) (X 0)) = X 0
  rw [rename_X]
  exact dehomogenizeZero_X_succ 0

@[simp]
theorem dehomogenize_X_one : dehomogenize R (X 1) = X 1 := by
  change dehomogenizeZero R (rename (finRotate 3) (X 1)) = X 1
  rw [rename_X]
  exact dehomogenizeZero_X_succ 1

@[simp]
theorem dehomogenize_X_two : dehomogenize R (X 2) = 1 := by
  change dehomogenizeZero R (rename (finRotate 3) (X 2)) = 1
  rw [rename_X]
  exact dehomogenizeZero_X_zero

private theorem dehomogenizeZero_monomial (m : Fin 3 →₀ ℕ) (c : R) :
    dehomogenizeZero R (monomial m c) = monomial m.tail c := by
  simp only [monomial_eq, Finsupp.prod_pow, map_mul, map_prod, map_pow, dehomogenizeZero_C,
    Fin.prod_univ_succ, dehomogenizeZero_X_zero, dehomogenizeZero_X_succ, one_pow, one_mul,
    Finsupp.tail_apply]

/-- Changing coefficients commutes with setting the last coordinate to one. -/
theorem dehomogenize_map (f : R →+* S) (F : MvPolynomial (Fin 3) R) :
    dehomogenize S (map f F) = map f (dehomogenize R F) := by
  change dehomogenizeZero S (rename (finRotate 3) (map f F)) =
    map f (dehomogenizeZero R (rename (finRotate 3) F))
  rw [← map_rename]
  generalize rename (finRotate 3) F = G
  induction G using MvPolynomial.induction_on' with
  | add G H hG hH => simp [hG, hH]
  | monomial m c => simp [dehomogenizeZero_monomial]

/-- Evaluation on the affine chart is evaluation of the dehomogenized polynomial. -/
theorem eval_dehomogenize (F : MvPolynomial (Fin 3) R) (p : R × R) :
    eval ![p.1, p.2] (dehomogenize R F) = eval ![p.1, p.2, 1] F := by
  change eval ![p.1, p.2] (Polynomial.eval 1 (finSuccEquiv R 2 (rename (finRotate 3) F))) = _
  rw [← Polynomial.eval_one_map, ← eval_eq_eval_mv_eval', eval_rename]
  congr 2
  funext i
  fin_cases i <;> rfl

/-- Evaluation on the affine chart commutes with a field extension. -/
theorem eval_dehomogenize_map [Algebra R S] (F : MvPolynomial (Fin 3) R) (p : S × S) :
    eval ![p.1, p.2] (dehomogenize S (map (algebraMap R S) F)) = aeval ![p.1, p.2, 1] F := by
  rw [eval_dehomogenize, eval_map, aeval_def]

private theorem degree_cons (i : ℕ) (m : Fin 2 →₀ ℕ) :
    (m.cons i).degree = i + m.degree :=
  Finsupp.sum_cons 2 m i

private theorem coeff_dehomogenizeZero {F : MvPolynomial (Fin 3) R} {d : ℕ}
    (hF : F.IsHomogeneous d) (m : Fin 2 →₀ ℕ) :
    (dehomogenizeZero R F).coeff m = F.coeff (m.cons (d - m.degree)) := by
  change (Polynomial.eval 1 (finSuccEquiv R 2 F)).coeff m = _
  rw [Polynomial.eval_eq_sum_range]
  simp only [one_pow, mul_one, coeff_sum, finSuccEquiv_coeff_coeff]
  apply Finset.sum_eq_single
  · intro i _ hi
    exact hF.coeff_eq_zero (by rw [degree_cons]; omega)
  · intro hi
    rw [Finset.mem_range, not_lt] at hi
    rw [← finSuccEquiv_coeff_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    simp

private theorem homogeneous_eq_of_dehomogenizeZero_eq {F G : MvPolynomial (Fin 3) R} {d : ℕ}
    (hF : F.IsHomogeneous d) (hG : G.IsHomogeneous d)
    (h : dehomogenizeZero R F = dehomogenizeZero R G) : F = G := by
  ext m
  by_cases hm : m.degree = d
  · have hm' : d - m.tail.degree = m 0 := by
      have hc := degree_cons (m 0) m.tail
      rw [Finsupp.cons_tail, hm] at hc
      omega
    have hcoeff := congrArg (fun H : MvPolynomial (Fin 2) R => H.coeff m.tail) h
    simpa only [coeff_dehomogenizeZero hF, coeff_dehomogenizeZero hG, hm', Finsupp.cons_tail]
      using hcoeff
  · rw [hF.coeff_eq_zero hm, hG.coeff_eq_zero hm]

private theorem totalDegree_dehomogenizeZero_le {F : MvPolynomial (Fin 3) R} {d : ℕ}
    (hF : F.IsHomogeneous d) : (dehomogenizeZero R F).totalDegree ≤ d := by
  apply Finset.sup_le
  intro m hm
  change m.degree ≤ d
  by_contra! hmd
  exact (mem_support_iff.mp hm) (by
    rw [coeff_dehomogenizeZero hF]
    exact hF.coeff_eq_zero (by rw [degree_cons]; omega))

private noncomputable def homogenizeTo (d : ℕ) (G : MvPolynomial (Fin 2) R) :
    MvPolynomial (Fin 3) R :=
  ∑ m ∈ G.support, monomial (m.cons (d - m.degree)) (G.coeff m)

private theorem isHomogeneous_homogenizeTo {d : ℕ} {G : MvPolynomial (Fin 2) R}
    (hG : G.totalDegree ≤ d) : (homogenizeTo d G).IsHomogeneous d := by
  refine IsHomogeneous.sum _ _ _ fun m hm => isHomogeneous_monomial _ ?_
  have hd : m.degree ≤ d := (le_totalDegree hm).trans hG
  rw [degree_cons]
  omega

private theorem dehomogenizeZero_homogenizeTo (d : ℕ) (G : MvPolynomial (Fin 2) R) :
    dehomogenizeZero R (homogenizeTo d G) = G := by
  unfold homogenizeTo
  rw [map_sum]
  refine Eq.trans (Finset.sum_congr rfl fun m _ => ?_) G.as_sum.symm
  rw [dehomogenizeZero_monomial, Finsupp.tail_cons]

/-- Every affine equation of total degree at most `d` is the dehomogenization of a form
of degree `d`. -/
theorem exists_homogeneous_dehomogenize {d : ℕ} {G : MvPolynomial (Fin 2) R}
    (hG : G.totalDegree ≤ d) :
    ∃ F : MvPolynomial (Fin 3) R, F.IsHomogeneous d ∧ dehomogenize R F = G := by
  let e := finRotate 3
  refine ⟨rename e.symm (homogenizeTo d G), (isHomogeneous_homogenizeTo hG).rename_isHomogeneous,
    ?_⟩
  change dehomogenizeZero R (rename e (rename e.symm (homogenizeTo d G))) = G
  rw [rename_rename, e.self_comp_symm, rename_id_apply, dehomogenizeZero_homogenizeTo]

end Semiring

section Field

variable {E : Type*} [Field E]

private theorem totalDegree_dehomogenizeZero {F : MvPolynomial (Fin 3) E} {d : ℕ}
    (hF : F.IsHomogeneous d) (hX : ¬ X (0 : Fin 3) ∣ F) :
    (dehomogenizeZero E F).totalDegree = d := by
  refine le_antisymm (totalDegree_dehomogenizeZero_le hF) ?_
  have hcoeff : (finSuccEquiv E 2 F).coeff 0 ≠ 0 :=
    fun h => hX (X_zero_dvd_of_restrictLine_eq_zero h)
  obtain ⟨m, hm⟩ := ne_zero_iff.mp hcoeff
  rw [finSuccEquiv_coeff_coeff] at hm
  have hd : m.degree = d := by
    by_contra hmd
    exact hm (hF.coeff_eq_zero (by simpa only [degree_cons, zero_add] using hmd))
  have hm' : m ∈ (dehomogenizeZero E F).support :=
    mem_support_iff.mpr (by simpa only [coeff_dehomogenizeZero hF, hd, Nat.sub_self] using hm)
  exact hd ▸ le_totalDegree hm'

private theorem dehomogenizeZero_isUnit_or_irreducible {F : MvPolynomial (Fin 3) E} {d : ℕ}
    (hF : F.IsHomogeneous d) (hI : Irreducible F) : IsUnit (dehomogenizeZero E F) ∨
      (Irreducible (dehomogenizeZero E F) ∧ (dehomogenizeZero E F).totalDegree = d) := by
  by_cases hX : X (0 : Fin 3) ∣ F
  · obtain ⟨G, hG⟩ := hX
    have hnu : ¬ IsUnit (X (0 : Fin 3) : MvPolynomial (Fin 3) E) :=
      (irreducible_of_isHomogeneous_one (isHomogeneous_X E 0) (X_ne_zero 0)).not_isUnit
    have hu := (hI.isUnit_or_isUnit hG).resolve_left hnu
    left
    rw [hG, map_mul, dehomogenizeZero_X_zero, one_mul]
    exact hu.map _
  · have hd := totalDegree_dehomogenizeZero hF hX
    have hdpos : 0 < d := hF.totalDegree hI.ne_zero ▸ totalDegree_pos_of_irreducible hI
    have hF0 : dehomogenizeZero E F ≠ 0 := by
      intro he
      rw [he, totalDegree_zero] at hd
      omega
    refine Or.inr ⟨irreducible_iff.mpr ⟨?_, ?_⟩, hd⟩
    · intro hu
      have h0 := (isUnit_iff_totalDegree_of_isReduced.mp hu).2
      omega
    · intro G H hGH
      have hG0 := left_ne_zero_of_mul (hGH ▸ hF0)
      have hH0 := right_ne_zero_of_mul (hGH ▸ hF0)
      have hdeg : G.totalDegree + H.totalDegree = d := by
        rw [← totalDegree_mul_of_isDomain hG0 hH0, ← hGH, hd]
      have hGh := isHomogeneous_homogenizeTo (le_refl G.totalDegree)
      have hHh := isHomogeneous_homogenizeTo (le_refl H.totalDegree)
      have hmul := homogeneous_eq_of_dehomogenizeZero_eq hF (hdeg ▸ hGh.mul hHh) (by
        rw [map_mul, dehomogenizeZero_homogenizeTo, dehomogenizeZero_homogenizeTo, ← hGH])
      exact (hI.isUnit_or_isUnit hmul).imp
        (fun hu => dehomogenizeZero_homogenizeTo _ G ▸ hu.map (dehomogenizeZero E))
        (fun hu => dehomogenizeZero_homogenizeTo _ H ▸ hu.map (dehomogenizeZero E))

/-- The affine equation of an irreducible form is a unit or irreducible of the original degree. -/
theorem dehomogenize_isUnit_or_irreducible {F : MvPolynomial (Fin 3) E} {d : ℕ}
    (hF : F.IsHomogeneous d) (hI : Irreducible F) : IsUnit (dehomogenize E F) ∨
      (Irreducible (dehomogenize E F) ∧ (dehomogenize E F).totalDegree = d) := by
  apply dehomogenizeZero_isUnit_or_irreducible hF.rename_isHomogeneous
  exact (MulEquiv.irreducible_iff (renameEquiv E (finRotate 3)).toMulEquiv).mpr hI

/-- Divisibility of affine equations lifts to homogeneous forms if the divisor retains
its full degree on the affine chart. -/
theorem dehomogenize_dvd_iff {F G : MvPolynomial (Fin 3) E} {m n : ℕ}
    (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n) (hmn : m ≤ n)
    (hF0 : dehomogenize E F ≠ 0) (hm : (dehomogenize E F).totalDegree = m) :
    dehomogenize E F ∣ dehomogenize E G ↔ F ∣ G := by
  refine ⟨?_, map_dvd (dehomogenize E)⟩
  rintro ⟨H, hH⟩
  let e := renameEquiv E (finRotate 3)
  have hFr : (e F).IsHomogeneous m := hF.rename_isHomogeneous
  have hGr : (e G).IsHomogeneous n := hG.rename_isHomogeneous
  change dehomogenizeZero E (e F) ≠ 0 at hF0
  change (dehomogenizeZero E (e F)).totalDegree = m at hm
  change dehomogenizeZero E (e G) = dehomogenizeZero E (e F) * H at hH
  have hHdeg : H.totalDegree ≤ n - m := by
    by_cases hH0 : H = 0
    · simp [hH0]
    have hd := totalDegree_dehomogenizeZero_le hGr
    rw [hH, totalDegree_mul_of_isDomain hF0 hH0, hm] at hd
    omega
  have hh := isHomogeneous_homogenizeTo hHdeg
  have hdeg : m + (n - m) = n := by omega
  have heq := homogeneous_eq_of_dehomogenizeZero_eq hGr (hdeg ▸ hFr.mul hh) (by
    rw [map_mul, dehomogenizeZero_homogenizeTo, ← hH])
  exact (map_dvd_iff e).mp ⟨homogenizeTo (n - m) H, heq⟩

variable {k : Type*} [Field k] [Algebra k E] [Algebra.IsAlgebraic k E]

/-- The affine equation of a geometrically irreducible form, after an algebraic extension,
is a unit or is geometrically irreducible and has the original total degree. -/
theorem dehomogenize_geomIrreducible_or_isUnit {F : MvPolynomial (Fin 3) k} {d : ℕ}
    (hF : F.IsHomogeneous d) (hI : GeomIrreducible F) :
    let f := dehomogenize E (map (algebraMap k E) F)
    IsUnit f ∨ (Irreducible (map (algebraMap E (AlgebraicClosure E)) f) ∧ f.totalDegree = d) := by
  dsimp only
  let K := AlgebraicClosure E
  let f := dehomogenize E (map (algebraMap k E) F)
  have hmap : map (algebraMap E K) f = dehomogenize K (map (algebraMap k K) F) := by
    dsimp only [f]
    rw [← dehomogenize_map, map_map, ← IsScalarTower.algebraMap_eq k E K]
  have hI' := (geomIrreducible_iff_of_isAlgClosure K F).mp hI
  rcases dehomogenize_isUnit_or_irreducible (hF.map (algebraMap k K)) hI' with hu | ⟨hi, hd⟩
  · exact Or.inl (isUnit_of_isUnit_map (algebraMap E K) (hmap ▸ hu))
  · refine Or.inr ⟨hmap ▸ hi, ?_⟩
    rw [← hmap, MvPolynomial.totalDegree,
      support_map_of_injective _ (algebraMap E K).injective] at hd
    exact hd

end Field

end MaximalLinearCombinations.Weil
