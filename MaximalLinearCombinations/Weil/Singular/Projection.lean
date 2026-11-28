module

public import MaximalLinearCombinations.Weil.Singular.AffineEquation
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.RingTheory.MvPolynomial.Expand

/-!
# Directions for affine projection

For a plane equation of degree less than the size of the field, there is a direction
on which the top homogeneous part and a nonzero directional derivative both remain
nonzero. The direction gives a linear change of affine coordinates.
-/

@[expose] public section

open MvPolynomial

namespace MaximalLinearCombinations.Weil

variable {E : Type*} [Field E]

/-- The derivative of an affine equation in the direction of a vector. -/
noncomputable def directionalDerivative (f : MvPolynomial (Fin 2) E) (u : Fin 2 → E) :
    MvPolynomial (Fin 2) E :=
  ∑ i, C (u i) * pderiv i f

/-- The top homogeneous part of a nonzero polynomial is nonzero. -/
theorem homogeneousComponent_totalDegree_ne_zero {f : MvPolynomial (Fin 2) E} (hf : f ≠ 0) :
    homogeneousComponent f.totalDegree f ≠ 0 := by
  classical
  have hne : f.support.Nonempty := by simpa [Finset.nonempty_iff_ne_empty] using hf
  obtain ⟨m, hm, hd⟩ := Finset.exists_mem_eq_sup f.support hne
    (fun m => m.sum fun _ e => e)
  have hmdeg : m.degree = f.totalDegree := hd.symm
  intro h
  have hc := congrArg (fun g : MvPolynomial (Fin 2) E => g.coeff m) h
  exact (mem_support_iff.mp hm) (by
    simpa only [coeff_homogeneousComponent, hmdeg, ite_true, AddMonoidAlgebra.coeff_zero,
      Finsupp.zero_apply] using hc)

/-- A direction can avoid both the zeros at infinity and the vanishing of the directional
derivative when the degree is strictly less than the field size. -/
theorem exists_separating_direction [Fintype E] {g f : MvPolynomial (Fin 2) E} {m : ℕ}
    (hg : g.IsHomogeneous m) (hg0 : g ≠ 0) (hm : m < Fintype.card E)
    (hf : ∃ i, pderiv i f ≠ 0) :
    ∃ u : Fin 2 → E, eval u g ≠ 0 ∧ directionalDerivative f u ≠ 0 := by
  classical
  obtain ⟨i, hi⟩ := hf
  obtain ⟨t, ht⟩ := ne_zero_iff.mp hi
  let l : MvPolynomial (Fin 2) E := ∑ j, C ((pderiv j f).coeff t) * X j
  have hl : l.IsHomogeneous 1 :=
    IsHomogeneous.sum _ _ _ fun j _ => isHomogeneous_C_mul_X _ j
  have hlcoeff : l.coeff (Finsupp.single i 1) = (pderiv i f).coeff t := by
    fin_cases i <;> simp [l, coeff_C_mul, coeff_X, Finsupp.single_left_inj one_ne_zero]
  have hl0 : l ≠ 0 := fun h => ht (by
    simpa only [h, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] using hlcoeff.symm)
  have hlin (u : Fin 2 → E) : eval u l = (directionalDerivative f u).coeff t := by
    simp only [l, directionalDerivative, map_sum, map_mul, eval_C, eval_X, coeff_sum,
      coeff_C_mul, mul_comm]
  by_contra! h
  have hcard : (↑(m + 1) : Cardinal) ≤ Cardinal.mk E := by
    rw [Cardinal.mk_fintype]
    exact_mod_cast hm
  have hzero : g * l = 0 :=
    (hg.mul hl).eq_zero_of_forall_eval_eq_zero_of_le_card (fun u => by
      rw [map_mul]
      by_cases hu : eval u g = 0
      · rw [hu, zero_mul]
      · rw [hlin, h u hu, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, mul_zero]) hcard
  exact (mul_ne_zero hg0 hl0) hzero

/-- Affine coordinates of a projective direction, with `none` denoting the horizontal
direction and `some a` denoting the direction `(a,1)`. -/
def affineProjectionDirection (s : Option E) : Fin 2 → E :=
  s.elim ![1, 0] fun a => ![a, 1]

private theorem directionalDerivative_smul (c : E) (f : MvPolynomial (Fin 2) E) (u : Fin 2 → E) :
    directionalDerivative f (c • u) = C c * directionalDerivative f u := by
  simp only [directionalDerivative, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum,
    mul_assoc]

/-- A separating direction can be chosen in the normalized projective chart. -/
theorem exists_affineProjectionDirection [Fintype E] {g f : MvPolynomial (Fin 2) E} {m : ℕ}
    (hg : g.IsHomogeneous m) (hg0 : g ≠ 0) (hm : m < Fintype.card E)
    (hf : ∃ i, pderiv i f ≠ 0) :
    ∃ s : Option E, eval (affineProjectionDirection s) g ≠ 0 ∧
      directionalDerivative f (affineProjectionDirection s) ≠ 0 := by
  obtain ⟨u, hgu, hfu⟩ := exists_separating_direction hg hg0 hm hf
  have hscalar {s : Option E} {c : E} (h : u = c • affineProjectionDirection s) :
      eval (affineProjectionDirection s) g ≠ 0 ∧
        directionalDerivative f (affineProjectionDirection s) ≠ 0 := by
    rw [h, hg.eval_smul] at hgu
    rw [h, directionalDerivative_smul] at hfu
    exact ⟨right_ne_zero_of_mul hgu, right_ne_zero_of_mul hfu⟩
  by_cases hu1 : u 1 = 0
  · refine ⟨none, hscalar (c := u 0) ?_⟩
    funext i
    fin_cases i <;> simp [affineProjectionDirection, hu1]
  · refine ⟨some (u 0 / u 1), hscalar (c := u 1) ?_⟩
    funext i
    fin_cases i
    · simpa [affineProjectionDirection, mul_comm (u 1)] using (div_mul_cancel₀ (u 0) hu1).symm
    · simp [affineProjectionDirection]

/-- The images of the variables under the linear substitution for a projection. -/
noncomputable def projectionVariables (s : Option E) : Fin 2 → MvPolynomial (Fin 2) E :=
  s.elim X fun a => ![C a * X 0 + X 1, X 0]

/-- The images of the variables under the inverse projection substitution. -/
noncomputable def inverseProjectionVariables (s : Option E) :
    Fin 2 → MvPolynomial (Fin 2) E :=
  s.elim X fun a => ![X 1, X 0 - C a * X 1]

/-- The invertible linear substitution that sends the first coordinate axis to
`affineProjectionDirection s`. -/
noncomputable def affineProjection (s : Option E) :
    MvPolynomial (Fin 2) E ≃ₐ[E] MvPolynomial (Fin 2) E :=
  AlgEquiv.ofAlgHom (aeval (projectionVariables s)) (aeval (inverseProjectionVariables s))
    (algHom_ext fun i => by
      cases s <;> fin_cases i <;> simp [projectionVariables, inverseProjectionVariables])
    (algHom_ext fun i => by
      cases s <;> fin_cases i <;> simp [projectionVariables, inverseProjectionVariables])

/-- The affine point change corresponding to the projection substitution. -/
def affineProjectionPoint (s : Option E) : E × E ≃ E × E :=
  s.elim (Equiv.refl _) fun a =>
    { toFun := fun p => (a * p.1 + p.2, p.1)
      invFun := fun p => (p.2, p.1 - a * p.2)
      left_inv := by intro p; simp
      right_inv := by intro p; simp }

/-- Evaluating a substituted equation is evaluation at the corresponding changed point. -/
theorem eval_affineProjection (s : Option E) (f : MvPolynomial (Fin 2) E) (p : E × E) :
    eval ![p.1, p.2] (affineProjection s f) =
      eval ![(affineProjectionPoint s p).1, (affineProjectionPoint s p).2] f := by
  change aeval ![p.1, p.2] (aeval (projectionVariables s) f) = _
  rw [comp_aeval_apply]
  change eval (fun i => eval ![p.1, p.2] (projectionVariables s i)) f = _
  congr 2
  funext i
  cases s <;> fin_cases i <;> simp [projectionVariables, affineProjectionPoint]

private theorem affineProjection_homogeneous {g : MvPolynomial (Fin 2) E} {n : ℕ}
    (s : Option E) (hg : g.IsHomogeneous n) : (affineProjection s g).IsHomogeneous n := by
  have h (i : Fin 2) : (projectionVariables s i).IsHomogeneous 1 := by
    cases s with
    | none => exact isHomogeneous_X E i
    | some a =>
      fin_cases i
      · exact (isHomogeneous_C_mul_X a 0).add (isHomogeneous_X E 1)
      · exact isHomogeneous_X E 0
  change (aeval (projectionVariables s) g).IsHomogeneous n
  simpa only [one_mul] using hg.aeval _ h

private theorem eval_affineProjection_axis (s : Option E) (f : MvPolynomial (Fin 2) E) :
    eval ![1, 0] (affineProjection s f) = eval (affineProjectionDirection s) f := by
  change aeval (![1, 0] : Fin 2 → E) (aeval (projectionVariables s) f) = _
  rw [comp_aeval_apply]
  change eval (fun i => eval ![1, 0] (projectionVariables s i)) f = _
  congr 2
  funext i
  cases s <;> fin_cases i <;> simp [projectionVariables, affineProjectionDirection]

private theorem coeff_finSuccEquiv_at_homogeneous_degree {g : MvPolynomial (Fin 2) E} {m : ℕ}
    (hg : g.IsHomogeneous m) :
    (finSuccEquiv E 1 g).coeff m = C (eval ![1, 0] g) := by
  have hdeg : (finSuccEquiv E 1 g).natDegree < m + 1 :=
    Nat.lt_succ_of_le ((natDegree_finSuccEquiv g ▸ degreeOf_le_totalDegree g 0).trans
      hg.totalDegree_le)
  have hcoeff (i : ℕ) (hi : i ∈ Finset.range m) :
      constantCoeff ((finSuccEquiv E 1 g).coeff i) = 0 := by
    have him : i < m := Finset.mem_range.mp hi
    apply (hg.finSuccEquiv_coeff_isHomogeneous i (m - i) (by omega)).coeff_eq_zero
    simp only [map_zero]
    omega
  have heval : eval ![1, 0] g = constantCoeff ((finSuccEquiv E 1 g).coeff m) := by
    have hvec : (![1, 0] : Fin 2 → E) = Fin.cons 1 (0 : Fin 1 → E) := by
      funext i
      fin_cases i <;> rfl
    rw [hvec]
    simp_rw [eval_eq_eval_mv_eval', Polynomial.eval_one_map,
      Polynomial.eval_eq_sum_range' hdeg, eval_zero, one_pow, mul_one, map_sum,
      Finset.sum_range_succ, Finset.sum_eq_zero hcoeff, zero_add]
  rw [heval, constantCoeff_eq]
  exact totalDegree_eq_zero_iff_eq_C.mp ((hg.finSuccEquiv_coeff_isHomogeneous m 0
    (add_zero m)).totalDegree_le.antisymm (Nat.zero_le _))

/-- The coefficient of the highest possible power of the projection variable is the
value of the highest homogeneous part in the projection direction. -/
theorem coeff_affineProjection_top (s : Option E) (f : MvPolynomial (Fin 2) E) :
    (finSuccEquiv E 1 (affineProjection s f)).coeff f.totalDegree =
      C (eval (affineProjectionDirection s) (homogeneousComponent f.totalDegree f)) := by
  classical
  let m := f.totalDegree
  let g (i : ℕ) := affineProjection s (homogeneousComponent i f)
  have hg (i : ℕ) : (g i).IsHomogeneous i :=
    affineProjection_homogeneous s (homogeneousComponent_isHomogeneous i f)
  have heq : affineProjection s f = ∑ i ∈ Finset.range (m + 1), g i := by
    have h := congrArg (affineProjection s) (sum_homogeneousComponent f)
    simpa [g] using h.symm
  have hcoeff (i : ℕ) (hi : i ∈ Finset.range m) :
      (finSuccEquiv E 1 (g i)).coeff m = 0 := by
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    rw [natDegree_finSuccEquiv]
    exact ((degreeOf_le_totalDegree _ _).trans (hg i).totalDegree_le).trans_lt
      (Finset.mem_range.mp hi)
  change (finSuccEquiv E 1 (affineProjection s f)).coeff m = _
  rw [heq, map_sum, Polynomial.finsetSum_coeff, Finset.sum_range_succ,
    Finset.sum_eq_zero hcoeff, zero_add, coeff_finSuccEquiv_at_homogeneous_degree (hg m)]
  exact congrArg C (eval_affineProjection_axis s (homogeneousComponent m f))

/-- A linear change of coordinates does not increase the total degree. -/
theorem totalDegree_affineProjection_le (s : Option E) (f : MvPolynomial (Fin 2) E) :
    (affineProjection s f).totalDegree ≤ f.totalDegree := by
  have heq : affineProjection s f = ∑ i ∈ Finset.range (f.totalDegree + 1),
      affineProjection s (homogeneousComponent i f) := by
    have h := congrArg (affineProjection s) (sum_homogeneousComponent f)
    simpa using h.symm
  rw [heq]
  apply totalDegree_finsetSum_le
  intro i hi
  exact (affineProjection_homogeneous s
    (homogeneousComponent_isHomogeneous i f)).totalDegree_le.trans
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))

private theorem directionalDerivative_add (u : Fin 2 → E) (p q : MvPolynomial (Fin 2) E) :
    directionalDerivative (p + q) u = directionalDerivative p u + directionalDerivative q u := by
  simp only [directionalDerivative, map_add, mul_add, Finset.sum_add_distrib]

private theorem directionalDerivative_mul (u : Fin 2 → E) (p q : MvPolynomial (Fin 2) E) :
    directionalDerivative (p * q) u =
      p * directionalDerivative q u + q * directionalDerivative p u := by
  simp only [directionalDerivative, Fin.sum_univ_two, pderiv_mul]
  ring

private theorem directionalDerivative_X (u : Fin 2 → E) (i : Fin 2) :
    directionalDerivative (X i) u = C (u i) := by
  fin_cases i <;> simp [directionalDerivative, pderiv_X]

private theorem pderiv_projectionVariables (s : Option E) (i : Fin 2) :
    pderiv 0 (projectionVariables s i) = C (affineProjectionDirection s i) := by
  cases s <;> fin_cases i <;>
    simp [projectionVariables, affineProjectionDirection, pderiv_X]

private theorem affineProjection_C (s : Option E) (a : E) :
    affineProjection s (C a) = C a := (affineProjection s).commutes a

private theorem affineProjection_X (s : Option E) (i : Fin 2) :
    affineProjection s (X i) = projectionVariables s i := aeval_X _ i

/-- Extending the coefficient field commutes with the projection substitution. -/
theorem map_affineProjection {L : Type*} [Field L] (a : E →+* L) (s : Option E)
    (f : MvPolynomial (Fin 2) E) :
    map a (affineProjection s f) = affineProjection (s.map a) (map a f) := by
  have hvars (i : Fin 2) :
      map a (projectionVariables s i) = projectionVariables (s.map a) i := by
    cases s <;> fin_cases i <;> simp [projectionVariables]
  induction f using MvPolynomial.induction_on with
  | C c => simp [affineProjection_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, map_X, affineProjection_X, hp, hvars]

/-- Changing affine coordinates preserves geometric irreducibility. -/
theorem irreducible_map_affineProjection (s : Option E) {f : MvPolynomial (Fin 2) E}
    (hf : Irreducible (map (algebraMap E (AlgebraicClosure E)) f)) :
    Irreducible (map (algebraMap E (AlgebraicClosure E)) (affineProjection s f)) := by
  rw [map_affineProjection]
  exact (MulEquiv.irreducible_iff (affineProjection (s.map (algebraMap E _))).toMulEquiv).mpr hf

/-- The first partial derivative after a change of coordinates is the substituted
directional derivative of the original equation. -/
theorem pderiv_affineProjection (s : Option E) (f : MvPolynomial (Fin 2) E) :
    pderiv 0 (affineProjection s f) =
      affineProjection s (directionalDerivative f (affineProjectionDirection s)) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [affineProjection_C, directionalDerivative]
  | add p q hp hq => simp only [map_add, hp, hq, directionalDerivative_add]
  | mul_X p i hp =>
    simp only [map_mul, pderiv_mul, hp, directionalDerivative_mul, directionalDerivative_X,
      map_add, affineProjection_X, pderiv_projectionVariables, affineProjection_C]
    ring

private theorem derivative_finSuccEquiv (p : MvPolynomial (Fin 2) E) :
    (finSuccEquiv E 1 (pderiv 0 p)) = Polynomial.derivative (finSuccEquiv E 1 p) := by
  have hC (a : E) : finSuccEquiv E 1 (C a) = Polynomial.C (C a) := by
    simp [finSuccEquiv_apply]
  have hX : finSuccEquiv E 1 (X (1 : Fin 2)) = Polynomial.C (X (0 : Fin 1)) :=
    finSuccEquiv_X_succ (j := 0)
  induction p using MvPolynomial.induction_on with
  | C a => simp [hC]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    fin_cases i <;>
      simp [pderiv_X, hp, hX, finSuccEquiv_X_zero, Polynomial.derivative_mul, mul_comm]

/-- A finite-field equation of degree less than the field size admits a separating
projection with nonzero constant leading coefficient and the original degree. -/
theorem exists_affineProjection [Fintype E] {f : MvPolynomial (Fin 2) E} (hf : f ≠ 0)
    (hm : f.totalDegree < Fintype.card E) (hder : ∃ i, pderiv i f ≠ 0) :
    ∃ s : Option E,
      let f' := affineProjection s f
      let P := finSuccEquiv E 1 f'
      f'.totalDegree = f.totalDegree ∧ P.natDegree = f.totalDegree ∧
        (∃ c : E, c ≠ 0 ∧ P.leadingCoeff = C c) ∧ Polynomial.derivative P ≠ 0 := by
  obtain ⟨s, hs, hd⟩ := exists_affineProjectionDirection
    (homogeneousComponent_isHomogeneous f.totalDegree f)
    (homogeneousComponent_totalDegree_ne_zero hf) hm hder
  let f' := affineProjection s f
  let P := finSuccEquiv E 1 f'
  let c := eval (affineProjectionDirection s) (homogeneousComponent f.totalDegree f)
  have hc : P.coeff f.totalDegree = C c := coeff_affineProjection_top s f
  have hn : P.coeff f.totalDegree ≠ 0 := hc ▸ C_ne_zero.mpr hs
  have hnd : P.natDegree = f.totalDegree := by
    apply le_antisymm _ (Polynomial.le_natDegree_of_ne_zero hn)
    change (finSuccEquiv E 1 f').natDegree ≤ f.totalDegree
    rw [natDegree_finSuccEquiv]
    exact (degreeOf_le_totalDegree _ _).trans (totalDegree_affineProjection_le s f)
  refine ⟨s, ?_, hnd, ⟨c, hs, ?_⟩, ?_⟩
  · refine (totalDegree_affineProjection_le s f).antisymm ?_
    rw [← hnd]
    change (finSuccEquiv E 1 f').natDegree ≤ f'.totalDegree
    rw [natDegree_finSuccEquiv]
    exact degreeOf_le_totalDegree _ _
  · rw [← Polynomial.coeff_natDegree, hnd, hc]
  · rw [← derivative_finSuccEquiv, pderiv_affineProjection]
    intro h
    apply hd
    apply (affineProjection s).injective
    apply (finSuccEquiv E 1).injective
    simpa only [map_zero] using h

/-- An irreducible affine equation over a finite field has a nonzero partial derivative. -/
theorem exists_pderiv_ne_zero_of_irreducible [Finite E] {f : MvPolynomial (Fin 2) E}
    (hf : Irreducible f) : ∃ i, pderiv i f ≠ 0 := by
  classical
  by_contra! hz
  obtain ⟨p, hp⟩ := CharP.exists E
  have hprime : p.Prime := CharP.char_is_prime E p
  have : ExpChar E p := .prime hprime
  have hsurj : Function.Surjective (frobenius E p) :=
    Finite.surjective_of_injective (frobenius E p).injective
  choose root hroot using hsurj
  have hdiv (m : Fin 2 →₀ ℕ) (hm : m ∈ f.support) (i : Fin 2) : p ∣ m i := by
    by_cases hmi : m i = 0
    · simp [hmi]
    have hle : Finsupp.single i 1 ≤ m :=
      Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hmi)
    let n : Fin 2 →₀ ℕ := m - Finsupp.single i 1
    have hnm : n + Finsupp.single i 1 = m := tsub_add_cancel_of_le hle
    have h := congrArg (fun g : MvPolynomial (Fin 2) E => g.coeff n) (hz i)
    rw [coeff_pderiv, hnm, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h
    have hnat : n i + 1 = m i := by
      have he := congrArg (fun s : Fin 2 →₀ ℕ => s i) hnm
      simpa only [Finsupp.add_apply, Finsupp.single_eq_same] using he
    have hv : (n i : E) + 1 = (m i : E) := by
      simpa only [Nat.cast_add, Nat.cast_one] using congrArg (fun n : ℕ => (n : E)) hnat
    rw [hv] at h
    exact (CharP.cast_eq_zero_iff E p _).mp
      ((mul_eq_zero.mp h).resolve_left (mem_support_iff.mp hm))
  let shrink (m : Fin 2 →₀ ℕ) : Fin 2 →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm fun i => m i / p
  let g := ∑ m ∈ f.support, monomial (shrink m) (root (f.coeff m))
  have hpow : g ^ p = f := by
    change frobenius (MvPolynomial (Fin 2) E) p g = f
    unfold g
    rw [map_sum]
    refine Eq.trans (Finset.sum_congr rfl fun m hm => ?_) f.as_sum.symm
    rw [frobenius_def, monomial_pow]
    change monomial (p • shrink m) (frobenius E p (root (f.coeff m))) = monomial m (f.coeff m)
    have he : p • shrink m = m := by
      apply Finsupp.ext
      intro i
      change p * (m i / p) = m i
      exact Nat.mul_div_cancel' (hdiv m hm i)
    rw [hroot, he]
  exact not_irreducible_pow hprime.ne_one (hpow.symm ▸ hf)

end MaximalLinearCombinations.Weil
