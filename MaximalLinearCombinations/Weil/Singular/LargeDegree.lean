module

public import MaximalLinearCombinations.HighDegree.RationalCount
public import MaximalLinearCombinations.Weil.Singular.AffineEquation
public import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Point counts when the degree exceeds the field size

The right-hand side of the plane point bound is at least the number of affine points when the
degree exceeds the field size, and also for equal degree and field size at least four. Over the
field with three elements, an irreducible cubic cannot vanish on the entire affine plane.
-/

@[expose] public section

open MvPolynomial

namespace MaximalLinearCombinations.Weil.Singular

private theorem affinePointBound_of_correction {k E : Type*} [Field k] [Field E] [Fintype E]
    [Algebra k E] (F : MvPolynomial (Fin 3) k) {r : ℕ}
    (h : Fintype.card E * (Fintype.card E - 1) ≤ r) :
    Nat.card {p : E × E // aeval ![p.1, p.2, 1] F = 0} ≤ Fintype.card E + 1 + r := by
  set q := Fintype.card E
  have hqprod : q * (q - 1) + q = q * q := by
    rw [Nat.mul_sub_one, Nat.sub_add_cancel (Nat.le_mul_self q)]
  calc
    Nat.card {p : E × E // aeval ![p.1, p.2, 1] F = 0} ≤ Nat.card (E × E) :=
      Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    _ = q * q := by rw [Nat.card_prod, Nat.card_eq_fintype_card]
    _ ≤ q + 1 + r := by omega

/-- If `m > #E`, the upper bound in `PointBound` follows from the size of the affine plane. -/
theorem card_affineZeros_le_of_card_lt_degree {k E : Type*} [Field k] [Field E] [Fintype E]
    [Algebra k E] (F : MvPolynomial (Fin 3) k) {m s : ℕ}
    (hm : Fintype.card E < m) (hs : Fintype.card E ≤ s ^ 2) :
    Nat.card {p : E × E // aeval ![p.1, p.2, 1] F = 0} ≤
      Fintype.card E + 1 + (m - 1) * (m - 2) * s := by
  have hs₁ : 1 ≤ s := Nat.pos_of_ne_zero fun hz => by
    simp [hz] at hs
  have hcorrection : Fintype.card E * (Fintype.card E - 1) ≤ (m - 1) * (m - 2) :=
    Nat.mul_le_mul (by omega) (by omega)
  apply affinePointBound_of_correction F
  simpa using Nat.mul_le_mul hcorrection hs₁

private theorem two_le_of_three_le_of_le_sq {q s : ℕ} (hq : 3 ≤ q) (hs : q ≤ s ^ 2) : 2 ≤ s := by
  by_contra! hsmall
  have h : s ^ 2 ≤ 1 := Nat.pow_le_pow_left (by omega : s ≤ 1) 2
  omega

/-- If the field has at least four elements and the degree is at least its size, the upper bound
in `PointBound` covers the entire affine plane. -/
theorem card_affineZeros_le_of_four_le_card_le_degree {k E : Type*} [Field k] [Field E] [Fintype E]
    [Algebra k E] (F : MvPolynomial (Fin 3) k) {m s : ℕ}
    (hq : 4 ≤ Fintype.card E) (hm : Fintype.card E ≤ m) (hs : Fintype.card E ≤ s ^ 2) :
    Nat.card {p : E × E // aeval ![p.1, p.2, 1] F = 0} ≤
      Fintype.card E + 1 + (m - 1) * (m - 2) * s := by
  have hs₂ := two_le_of_three_le_of_le_sq (by omega) hs
  have hmul : Fintype.card E ≤ (m - 2) * s := by
    calc
      Fintype.card E ≤ (m - 2) * 2 := by omega
      _ ≤ (m - 2) * s := Nat.mul_le_mul_left _ hs₂
  apply affinePointBound_of_correction F
  rw [mul_comm (Fintype.card E), mul_assoc]
  exact Nat.mul_le_mul (by omega) hmul

private theorem mvPolynomial_eq_zero_of_eval_eq_zero {E : Type*} [Field E] [Fintype E]
    {n : ℕ} {f : MvPolynomial (Fin n) E} (hdeg : ∀ i, f.degreeOf i < Fintype.card E)
    (hzero : ∀ x, eval x f = 0) : f = 0 := by
  induction n with
  | zero =>
    obtain ⟨a, rfl⟩ := C_surjective (Fin 0) f
    have ha : a = 0 := by simpa using hzero Fin.elim0
    simp [ha]
  | succ n ih =>
    apply (finSuccEquiv E n).injective
    rw [map_zero]
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro j
    change (finSuccEquiv E n f).coeff j = (0 : Polynomial (MvPolynomial (Fin n) E)).coeff j
    rw [Polynomial.coeff_zero]
    refine ih (fun i => (degreeOf_coeff_finSuccEquiv f i j).trans_lt (hdeg i.succ)) fun v => ?_
    let g : Polynomial E := (finSuccEquiv E n f).map (eval v)
    have hg : g = 0 := by
      apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero g Function.injective_id
      · intro y
        exact (eval_eq_eval_mv_eval' v y f).symm.trans (hzero (Fin.cons y v))
      · refine Polynomial.natDegree_map_le.trans_lt ?_
        rw [natDegree_finSuccEquiv]
        exact hdeg 0
    rw [← Polynomial.coeff_map]
    change g.coeff j = 0
    simp [hg]

private theorem thirdPower_coeff {E : Type*} [Field E] [Fintype E] (hq : Fintype.card E = 3)
    (a : E) : a ^ 3 = a := by
  simpa [hq] using FiniteField.pow_card a

private theorem degreeOf_sub_axis_cubics_lt_three {E : Type*} [Field E] {f : MvPolynomial (Fin 2) E}
    (hdeg : f.totalDegree ≤ 3) (a b : E)
    (ha : a = f.coeff (Finsupp.single 0 3)) (hb : b = f.coeff (Finsupp.single 1 3))
    (i : Fin 2) : (f - (C a * (X 0 ^ 3 - X 0) + C b * (X 1 ^ 3 - X 1))).degreeOf i < 3 := by
  classical
  let z : MvPolynomial (Fin 2) E := C a * (X 0 ^ 3 - X 0) + C b * (X 1 ^ 3 - X 1)
  have haxis (c : E) (j : Fin 2) : (C c * (X j ^ 3 - X j)).totalDegree ≤ 3 := by
    have hx : (X j ^ 3 - X j : MvPolynomial (Fin 2) E).totalDegree ≤ 3 := by
      have h := totalDegree_sub (X j ^ 3 : MvPolynomial (Fin 2) E) (X j)
      simpa [totalDegree_X_pow, totalDegree_X] using h
    exact (totalDegree_mul _ _).trans (by simpa using hx)
  have hz : z.totalDegree ≤ 3 := (totalDegree_add _ _).trans (max_le (haxis a 0) (haxis b 1))
  have hsub : (f - z).totalDegree ≤ 3 := (totalDegree_sub _ _).trans (max_le hdeg hz)
  apply (degreeOf_lt_iff (by decide : 0 < 3)).mpr
  intro m hm
  have hdeg' := (le_totalDegree hm).trans hsub
  change m.sum (fun _ j => j) ≤ 3 at hdeg'
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hdeg'
  by_contra! hmi
  have finTwo (j : Fin 2) : j = 0 ∨ j = 1 := by fin_cases j <;> decide
  have heq : m = Finsupp.single i 3 := by
    ext j
    rcases finTwo i with rfl | rfl <;> rcases finTwo j with rfl | rfl <;> simp <;> omega
  subst m
  apply (mem_support_iff.mp hm)
  fin_cases i <;>
    norm_num [z, ha, hb, MvPolynomial.coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X,
      Finsupp.ext_iff, Fin.forall_fin_succ, Finsupp.single_apply]

private theorem cubic_factorization_of_eval_eq_zero {E : Type*} [Field E] [Fintype E]
    (hq : Fintype.card E = 3) {f : MvPolynomial (Fin 2) E} (hdeg : f.totalDegree ≤ 3)
    (hzero : ∀ v, eval v f = 0) :
    ∃ L : MvPolynomial (Fin 2) E, f = L * (L ^ 2 - 1) ∧ L.IsHomogeneous 1 := by
  let a := f.coeff (Finsupp.single 0 3)
  let b := f.coeff (Finsupp.single 1 3)
  let z : MvPolynomial (Fin 2) E := C a * (X 0 ^ 3 - X 0) + C b * (X 1 ^ 3 - X 1)
  have hz : f = z := by
    apply sub_eq_zero.mp
    apply mvPolynomial_eq_zero_of_eval_eq_zero
    · intro i
      rw [hq]
      exact degreeOf_sub_axis_cubics_lt_three hdeg a b rfl rfl i
    · intro v
      simp [z, hzero v, thirdPower_coeff hq]
  let L : MvPolynomial (Fin 2) E := C a * X 0 + C b * X 1
  refine ⟨L, ?_, ((isHomogeneous_X E 0).C_mul a).add ((isHomogeneous_X E 1).C_mul b)⟩
  have h3 : (3 : E) = 0 := by simpa [hq] using FiniteField.cast_card_eq_zero E
  have h3' : (3 : MvPolynomial (Fin 2) E) = 0 := by
    simpa only [map_ofNat, map_zero] using congrArg (C : E →+* MvPolynomial (Fin 2) E) h3
  have hcub : L ^ 3 = (C a * X 0) ^ 3 + (C b * X 1) ^ 3 := by
    dsimp [L]
    linear_combination ((C a * X 0) ^ 2 * (C b * X 1) +
      (C a * X 0) * (C b * X 1) ^ 2) * h3'
  rw [hz, show L * (L ^ 2 - 1) = L ^ 3 - L by ring, hcub]
  simp only [mul_pow, ← map_pow, thirdPower_coeff hq]
  unfold z L
  ring

/-- Over the field with three elements, an irreducible cubic misses at least one affine point. -/
theorem card_affineZeros_le_of_card_eq_three {k E : Type*} [Field k] [Field E] [Fintype E]
    [Algebra k E] (hq : Fintype.card E = 3) {F : MvPolynomial (Fin 3) k}
    (hF : F.IsHomogeneous 3) (hIrr : GeomIrreducible F) :
    Nat.card {p : E × E // aeval ![p.1, p.2, 1] F = 0} ≤ 8 := by
  classical
  let _ : FiniteDimensional k E := Module.Finite.of_finite
  let f := dehomogenize E (map (algebraMap k E) F)
  have hn : ∃ p : E × E, aeval ![p.1, p.2, 1] F ≠ 0 := by
    by_contra! hall
    have hfz (x : Fin 2 → E) : eval x f = 0 := by
      have hv : ![x 0, x 1] = x := by ext i; fin_cases i <;> rfl
      rw [← hv]
      exact (eval_dehomogenize_map F (x 0, x 1)).trans (hall (x 0, x 1))
    rcases dehomogenize_geomIrreducible_or_isUnit (E := E) hF hIrr with hu | ⟨hi, hd⟩
    · exact (hu.map (eval ![0, 0])).ne_zero (hfz _)
    · have hi' : Irreducible f := irreducible_of_irreducible_map _ hi
      change f.totalDegree = 3 at hd
      obtain ⟨L, hf, hL⟩ := cubic_factorization_of_eval_eq_zero hq hd.le hfz
      have hL0 : L ≠ 0 := fun hz => hi'.ne_zero (by simp [hf, hz])
      have hLnu : ¬ IsUnit L := (irreducible_of_isHomogeneous_one hL hL0).not_isUnit
      have hother := (hi'.isUnit_or_isUnit hf).resolve_left hLnu
      have hother0 : L ^ 2 - 1 ≠ 0 := fun hz => hi'.ne_zero (by rw [hf, hz, mul_zero])
      have hdeg := totalDegree_mul_of_isDomain hL0 hother0
      rw [← hf, hd, hL.totalDegree hL0, (isUnit_iff_totalDegree_of_isReduced.mp hother).2] at hdeg
      omega
  obtain ⟨p, hp⟩ := hn
  have hc := Finite.card_subtype_lt (p := fun p : E × E => aeval ![p.1, p.2, 1] F = 0) (x := p) hp
  have hplane : Nat.card (E × E) = 9 := by simp [Nat.card_eq_fintype_card, hq]
  rw [hplane] at hc
  omega

/-- For degrees at least three, the point estimate in `PointBound` holds whenever the degree
is at least the size of the coefficient field of the affine points. -/
theorem pointBound_of_card_le_degree {k E : Type*} [Field k] [Field E] [Fintype E] [Algebra k E]
    {F : MvPolynomial (Fin 3) k} {m s : ℕ} (hm₃ : 3 ≤ m) (hm : Fintype.card E ≤ m)
    (hF : F.IsHomogeneous m) (hIrr : GeomIrreducible F) (hs : Fintype.card E ≤ s ^ 2) :
    Nat.card {p : E × E // aeval ![p.1, p.2, 1] F = 0} ≤
      Fintype.card E + 1 + (m - 1) * (m - 2) * s := by
  by_cases hlt : Fintype.card E < m
  · exact card_affineZeros_le_of_card_lt_degree F hlt hs
  by_cases hq : 4 ≤ Fintype.card E
  · exact card_affineZeros_le_of_four_le_card_le_degree F hq hm hs
  have hq₃ : Fintype.card E = 3 := by omega
  have hs₂ := two_le_of_three_le_of_le_sq (by omega) hs
  have hm₃' : m = 3 := by omega
  subst m
  exact (card_affineZeros_le_of_card_eq_three hq₃ hF hIrr).trans (by rw [hq₃]; omega)

end MaximalLinearCombinations.Weil.Singular
