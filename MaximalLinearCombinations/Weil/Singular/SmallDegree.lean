module

public import MaximalLinearCombinations.Evaluation
public import MaximalLinearCombinations.Factor
public import MaximalLinearCombinations.HighDegree.RationalCount
public import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Affine point bounds in small degrees

Degree-zero forms cannot be geometrically irreducible. For a nonzero linear form, one affine
coordinate determines the other unless the affine equation is a nonzero constant. For a conic,
the lines through one affine point have at most one other point each, and the tangent direction
is available for the given point itself.
-/

@[expose] public section

open MvPolynomial

namespace MaximalLinearCombinations.Weil.Singular

variable {k : Type*} [Field k] {E : Type*} [Field E] [Algebra k E]

/-- A degree-zero form cannot be geometrically irreducible. -/
theorem not_geomIrreducible_of_isHomogeneous_zero {F : MvPolynomial (Fin 3) k}
    (hF : F.IsHomogeneous 0) : ¬ GeomIrreducible F := by
  intro hIrr
  have hpos := totalDegree_pos_of_irreducible hIrr.irreducible
  rw [hF.totalDegree hIrr.ne_zero] at hpos
  exact (Nat.lt_irrefl _ hpos)

/-- A nonzero linear form has at most `#E` affine zeros. -/
theorem card_affineZeros_le_of_isHomogeneous_one [Fintype E] {F : MvPolynomial (Fin 3) k}
    (hF : F.IsHomogeneous 1) (hF0 : F ≠ 0) :
    Nat.card {p : E × E // aeval ![p.1, p.2, 1] F = 0} ≤ Fintype.card E := by
  let a := F.coeff (Finsupp.single 0 1)
  let b := F.coeff (Finsupp.single 1 1)
  let c := F.coeff (Finsupp.single 2 1)
  let φ := algebraMap k E
  have hline (p : {p : E × E // aeval ![p.1, p.2, 1] F = 0}) :
      φ a * p.1.1 + φ b * p.1.2 + φ c = 0 := by
    simpa [aeval_of_isHomogeneous_one _ hF, Fin.sum_univ_three, Algebra.smul_def, a, b, c, φ]
      using p.2
  rw [← Nat.card_eq_fintype_card]
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · have hc : c ≠ 0 := fun hc => hF0 (by
        rw [eq_sum_C_mul_X_of_isHomogeneous_one hF, Fin.sum_univ_three]
        change C a * X 0 + C b * X 1 + C c * X 2 = 0
        simp [ha, hb, hc])
      let _ : IsEmpty {p : E × E // aeval ![p.1, p.2, 1] F = 0} :=
        ⟨fun p => (map_ne_zero φ).mpr hc (by simpa [ha, hb] using hline p)⟩
      simp
    · have hbE : φ b ≠ 0 := (map_ne_zero φ).mpr hb
      refine Nat.card_le_card_of_injective (fun p => p.1.1) ?_
      intro p p' hp
      change p.1.1 = p'.1.1 at hp
      refine Subtype.ext (Prod.ext hp (mul_left_cancel₀ hbE ?_))
      have h := hline p
      rw [hp] at h
      linear_combination h - hline p'
  · have haE : φ a ≠ 0 := (map_ne_zero φ).mpr ha
    refine Nat.card_le_card_of_injective (fun p => p.1.2) ?_
    intro p p' hp
    change p.1.2 = p'.1.2 at hp
    refine Subtype.ext (Prod.ext (mul_left_cancel₀ haE ?_) hp)
    have h := hline p
    rw [hp] at h
    linear_combination h - hline p'

private noncomputable def conicPolynomial (a b c d e f : E) : MvPolynomial (Fin 3) E :=
  C a * X 0 ^ 2 + C b * (X 0 * X 1) + C c * X 1 ^ 2 +
    C d * (X 0 * X 2) + C e * (X 1 * X 2) + C f * X 2 ^ 2

private theorem isHomogeneous_conicPolynomial (a b c d e f : E) :
    (conicPolynomial a b c d e f).IsHomogeneous 2 := by
  let h (i j : Fin 3) := (isHomogeneous_X E i).mul (isHomogeneous_X E j)
  let hsq (i : Fin 3) := (isHomogeneous_X E i).pow 2
  exact ((((((hsq 0).C_mul a).add ((h 0 1).C_mul b)).add ((hsq 1).C_mul c)).add
    ((h 0 2).C_mul d)).add ((h 1 2).C_mul e)).add ((hsq 2).C_mul f)

private theorem exists_conicPolynomial {G : MvPolynomial (Fin 3) E} (hG : G.IsHomogeneous 2) :
    ∃ a b c d e f : E, G = conicPolynomial a b c d e f := by
  classical
  let s₀ := Finsupp.single (0 : Fin 3) (1 : ℕ)
  let s₁ := Finsupp.single (1 : Fin 3) (1 : ℕ)
  let s₂ := Finsupp.single (2 : Fin 3) (1 : ℕ)
  let a := G.coeff (Finsupp.single 0 2)
  let b := G.coeff (s₀ + s₁)
  let c := G.coeff (Finsupp.single 1 2)
  let d := G.coeff (s₀ + s₂)
  let e := G.coeff (s₁ + s₂)
  let f := G.coeff (Finsupp.single 2 2)
  refine ⟨a, b, c, d, e, f, ?_⟩
  have hmix (i j : Fin 3) : (X i * X j : MvPolynomial (Fin 3) E) =
      monomial (Finsupp.single i 1 + Finsupp.single j 1) 1 := by
    simp [X, monomial_mul_monomial]
  ext m
  by_cases hm : m.degree = 2
  · have hs : m 0 + m 1 + m 2 = 2 := by
      change m.sum (fun _ j => j) = 2 at hm
      rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three] at hm
    have hrepr : m = Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1) +
        Finsupp.single 2 (m 2) := by
      ext i
      fin_cases i <;> simp
    have hcases : (m 0 = 2 ∧ m 1 = 0 ∧ m 2 = 0) ∨ (m 0 = 1 ∧ m 1 = 1 ∧ m 2 = 0) ∨
        (m 0 = 0 ∧ m 1 = 2 ∧ m 2 = 0) ∨ (m 0 = 1 ∧ m 1 = 0 ∧ m 2 = 1) ∨
        (m 0 = 0 ∧ m 1 = 1 ∧ m 2 = 1) ∨ (m 0 = 0 ∧ m 1 = 0 ∧ m 2 = 2) := by omega
    rw [hrepr]
    rcases hcases with ⟨h₀, h₁, h₂⟩ | ⟨h₀, h₁, h₂⟩ | ⟨h₀, h₁, h₂⟩ |
      ⟨h₀, h₁, h₂⟩ | ⟨h₀, h₁, h₂⟩ | ⟨h₀, h₁, h₂⟩
    all_goals
      simp only [h₀, h₁, h₂, Finsupp.single_zero, zero_add, add_zero, conicPolynomial,
        X_pow_eq_monomial, hmix]
      norm_num [coeff_C_mul, coeff_monomial, s₀, s₁, s₂, a, b, c, d, e, f,
        Finsupp.ext_iff, Fin.forall_fin_succ, Finsupp.single_apply]
  · rw [hG.coeff_eq_zero hm, (isHomogeneous_conicPolynomial a b c d e f).coeff_eq_zero hm]

private noncomputable def shiftedVariables (a b : E) : Fin 3 → MvPolynomial (Fin 3) E :=
  ![X 0 + C a * X 2, X 1 + C b * X 2, X 2]

private noncomputable def shiftCoordinates (a b : E) :
    MvPolynomial (Fin 3) E ≃ₐ[E] MvPolynomial (Fin 3) E := by
  refine AlgEquiv.ofAlgHom (aeval (shiftedVariables a b)) (aeval (shiftedVariables (-a) (-b))) ?_ ?_
  all_goals
    ext i
    fin_cases i <;> simp [shiftedVariables]

private theorem eval_shiftCoordinates (a b x y : E) (G : MvPolynomial (Fin 3) E) :
    eval ![x, y, 1] (shiftCoordinates a b G) = eval ![x + a, y + b, 1] G := by
  have heq : (aeval ![x, y, (1 : E)]).comp (aeval (shiftedVariables a b)) =
      aeval ![x + a, y + b, 1] := by
    ext i
    fin_cases i <;> simp [shiftedVariables]
  exact AlgHom.congr_fun heq G

private theorem eval_conicPolynomial (a b c d e f x y : E) :
    eval ![x, y, 1] (conicPolynomial a b c d e f) =
      a * x ^ 2 + b * (x * y) + c * y ^ 2 + d * x + e * y + f := by
  simp [conicPolynomial]

private theorem shiftCoordinates_conicPolynomial (x y a b c d e f : E) :
    shiftCoordinates x y (conicPolynomial a b c d e f) =
      conicPolynomial a b c (2 * a * x + b * y + d) (b * x + 2 * c * y + e)
        (a * x ^ 2 + b * (x * y) + c * y ^ 2 + d * x + e * y + f) := by
  have hTwo : (C (2 : E) : MvPolynomial (Fin 3) E) = 2 := map_ofNat C 2
  change aeval (shiftedVariables x y) _ = _
  simp [conicPolynomial, shiftedVariables, map_add, map_mul, map_pow, hTwo]
  ring

private theorem irreducible_map_of_geomIrreducible [Finite E] {F : MvPolynomial (Fin 3) k}
    (h : GeomIrreducible F) : Irreducible (map (algebraMap k E) F) := by
  let _ : FiniteDimensional k E := Module.Finite.of_finite
  let i : E →ₐ[k] AlgebraicClosure k := IsAlgClosed.lift
  have hi : (i : E →+* AlgebraicClosure k).comp (algebraMap k E) =
      algebraMap k (AlgebraicClosure k) := RingHom.ext i.commutes
  apply irreducible_of_irreducible_map (i : E →+* AlgebraicClosure k)
  rwa [map_map, hi]

private def lineQuadratic (a b c : E) : Option E → E
  | none => c
  | some t => a + b * t + c * t ^ 2

private def lineLinear (d e : E) : Option E → E
  | none => e
  | some t => d + e * t

private theorem no_linear_factor {G L : MvPolynomial (Fin 3) E}
    (hG : G.IsHomogeneous 2) (hGirr : Irreducible G) (hL : L.IsHomogeneous 1) (hL0 : L ≠ 0) :
    ¬ L ∣ G := by
  intro h
  have hLirr := irreducible_of_isHomogeneous_one hL hL0
  have hdeg := totalDegree_le_of_dvd_of_isDomain (hLirr.associated_of_dvd hGirr h).symm.dvd hL0
  rw [hG.totalDegree hGirr.ne_zero, hL.totalDegree hL0] at hdeg
  omega

private theorem no_common_zero_direction {a b c d e : E}
    (hIrr : Irreducible (conicPolynomial a b c d e 0)) (dir : Option E) :
    lineQuadratic a b c dir = 0 → lineLinear d e dir ≠ 0 := by
  have hG := isHomogeneous_conicPolynomial a b c d e 0
  cases dir with
  | none =>
    intro hc he
    change c = 0 at hc
    change e = 0 at he
    apply no_linear_factor hG hIrr (isHomogeneous_X E 0) (X_ne_zero 0)
    refine ⟨C a * X 0 + C b * X 1 + C d * X 2, ?_⟩
    simp [conicPolynomial, hc, he]
    ring
  | some t =>
    intro hq hl
    change a + b * t + c * t ^ 2 = 0 at hq
    change d + e * t = 0 at hl
    have ha : a = -(b * t + c * t ^ 2) := by linear_combination hq
    have hd : d = -(e * t) := by linear_combination hl
    let L : MvPolynomial (Fin 3) E := X 1 - C t * X 0
    have hL : L.IsHomogeneous 1 :=
      (isHomogeneous_X E 1).sub ((isHomogeneous_X E 0).C_mul t)
    have hL0 : L ≠ 0 := by
      intro h
      simpa [L] using congrArg (eval ![(0 : E), 1, 0]) h
    apply no_linear_factor hG hIrr hL hL0
    refine ⟨C b * X 0 + C c * (X 1 + C t * X 0) + C e * X 2, ?_⟩
    simp [L, conicPolynomial, ha, hd, map_add, map_mul, map_pow]
    ring

private noncomputable def pointDirection (p : E × E) : Option E := by
  classical
  exact if p.1 = 0 then none else some (p.2 / p.1)

private noncomputable def directionScale (p : E × E) : E := by
  classical
  exact if p.1 = 0 then p.2 else p.1

private def pointOnDirection (t : E) : Option E → E × E
  | none => (0, t)
  | some r => (t, t * r)

private theorem pointOnDirection_scale (p : E × E) :
    pointOnDirection (directionScale p) (pointDirection p) = p := by
  obtain ⟨x, y⟩ := p
  by_cases hx : x = 0
  · simp [pointOnDirection, directionScale, pointDirection, hx]
  · simp [pointOnDirection, directionScale, pointDirection, hx, ← mul_div_assoc]

private theorem directionScale_ne_zero {p : E × E} (hp : p ≠ 0) : directionScale p ≠ 0 := by
  by_cases hx : p.1 = 0
  · simpa [directionScale, hx] using fun hy : p.2 = 0 => hp (Prod.ext hx hy)
  · simp [directionScale, hx]

private theorem eval_pointOnDirection (a b c d e t : E) (dir : Option E) :
    eval ![(pointOnDirection t dir).1, (pointOnDirection t dir).2, 1]
      (conicPolynomial a b c d e 0) = t * (t * lineQuadratic a b c dir + lineLinear d e dir) := by
  cases dir <;> simp [eval_conicPolynomial, pointOnDirection, lineQuadratic, lineLinear] <;> ring

private theorem card_centeredConic [Fintype E] {a b c d e : E}
    (hIrr : Irreducible (conicPolynomial a b c d e 0)) :
    Nat.card {p : E × E // eval ![p.1, p.2, 1] (conicPolynomial a b c d e 0) = 0} ≤
      Fintype.card E + 1 := by
  classical
  let Points := {p : E × E // eval ![p.1, p.2, 1] (conicPolynomial a b c d e 0) = 0}
  let tangent : Option E := if e = 0 then none else some (-d / e)
  have htan : lineLinear d e tangent = 0 := by
    by_cases he : e = 0
    · simp [tangent, he, lineLinear]
    · simp only [tangent, ite_eq_right he, lineLinear]
      rw [mul_comm e, div_mul_cancel₀ _ he, add_neg_cancel]
  have hradial (p : Points) (hp : p.1 ≠ 0) :
      directionScale p.1 * lineQuadratic a b c (pointDirection p.1) +
        lineLinear d e (pointDirection p.1) = 0 := by
    have h := p.2
    rw [← pointOnDirection_scale p.1, eval_pointOnDirection] at h
    exact (mul_eq_zero.mp h).resolve_left (directionScale_ne_zero hp)
  have hnotTan (p : Points) (hp : p.1 ≠ 0) : pointDirection p.1 ≠ tangent := by
    intro ht
    have h := hradial p hp
    rw [ht, htan, add_zero] at h
    exact no_common_zero_direction hIrr tangent
      ((mul_eq_zero.mp h).resolve_left (directionScale_ne_zero hp)) htan
  let f : Points → Option E := fun p => if p.1 = 0 then tangent else pointDirection p.1
  rw [← Nat.card_eq_fintype_card, ← Finite.card_option]
  refine Nat.card_le_card_of_injective f ?_
  intro p p' heq
  by_cases hp : p.1 = 0 <;> by_cases hp' : p'.1 = 0
  · exact Subtype.ext (hp.trans hp'.symm)
  · exact (hnotTan p' hp' (by simpa [f, hp, hp'] using heq.symm)).elim
  · exact (hnotTan p hp (by simpa [f, hp, hp'] using heq)).elim
  · have hdir : pointDirection p.1 = pointDirection p'.1 := by simpa [f, hp, hp'] using heq
    have h := hradial p hp
    have h' := hradial p' hp'
    rw [← hdir] at h'
    have hq : lineQuadratic a b c (pointDirection p.1) ≠ 0 := fun hz =>
      no_common_zero_direction hIrr _ hz (by simpa [hz] using h)
    have hs : directionScale p.1 = directionScale p'.1 :=
      mul_right_cancel₀ hq (by linear_combination h - h')
    apply Subtype.ext
    rw [← pointOnDirection_scale p.1, ← pointOnDirection_scale p'.1, hdir, hs]

/-- A geometrically irreducible conic has at most `#E + 1` affine zeros. -/
theorem card_affineZeros_le_of_isHomogeneous_two [Fintype E] {F : MvPolynomial (Fin 3) k}
    (hF : F.IsHomogeneous 2) (hIrr : GeomIrreducible F) :
    Nat.card {p : E × E // aeval ![p.1, p.2, 1] F = 0} ≤ Fintype.card E + 1 := by
  classical
  let Points := {p : E × E // aeval ![p.1, p.2, 1] F = 0}
  by_cases h : Nonempty Points
  · obtain ⟨p₀⟩ := h
    let G : MvPolynomial (Fin 3) E := map (algebraMap k E) F
    have hG : G.IsHomogeneous 2 := hF.map _
    let x₀ := p₀.1.1
    let y₀ := p₀.1.2
    let T := shiftCoordinates x₀ y₀
    have hGirr : Irreducible G := irreducible_map_of_geomIrreducible hIrr
    have hTirr : Irreducible (T G) := (MulEquiv.irreducible_iff T).mpr hGirr
    obtain ⟨a, b, c, d, e, f, hform⟩ := exists_conicPolynomial hG
    let d' := 2 * a * x₀ + b * y₀ + d
    let e' := b * x₀ + 2 * c * y₀ + e
    have hp₀ : eval ![x₀, y₀, 1] G = 0 := (eval_map_algebraMap _ _).trans p₀.2
    rw [hform, eval_conicPolynomial] at hp₀
    have hT : T G = conicPolynomial a b c d' e' 0 := by
      change shiftCoordinates x₀ y₀ G = _
      rw [hform, shiftCoordinates_conicPolynomial, hp₀]
    let toCentered (p : Points) :
        {p : E × E // eval ![p.1, p.2, 1] (conicPolynomial a b c d' e' 0) = 0} :=
      ⟨(p.1.1 - x₀, p.1.2 - y₀), by
        rw [← hT]
        simp only [T, eval_shiftCoordinates, sub_add_cancel]
        exact (eval_map_algebraMap _ _).trans p.2⟩
    refine (Nat.card_le_card_of_injective toCentered ?_).trans (card_centeredConic (hT ▸ hTirr))
    intro p p' heq
    have hx := congrArg (fun p => p.val.1) heq
    have hy := congrArg (fun p => p.val.2) heq
    exact Subtype.ext (Prod.ext (sub_left_inj.mp hx) (sub_left_inj.mp hy))
  · let _ : IsEmpty Points := not_nonempty_iff.mp h
    change Nat.card Points ≤ _
    simp

/-- The point estimate in `PointBound` holds in degrees at most two. -/
theorem pointBound_of_degree_le_two [Fintype E] {F : MvPolynomial (Fin 3) k} {m s : ℕ}
    (hm : m ≤ 2) (hF : F.IsHomogeneous m) (hIrr : GeomIrreducible F) :
    Nat.card {p : E × E // aeval ![p.1, p.2, 1] F = 0} ≤
      Fintype.card E + 1 + (m - 1) * (m - 2) * s := by
  obtain rfl | rfl | rfl : m = 0 ∨ m = 1 ∨ m = 2 := by omega
  · exact (not_geomIrreducible_of_isHomogeneous_zero hF hIrr).elim
  · exact (card_affineZeros_le_of_isHomogeneous_one hF hIrr.ne_zero).trans (by omega)
  · simpa using card_affineZeros_le_of_isHomogeneous_two hF hIrr

end MaximalLinearCombinations.Weil.Singular
