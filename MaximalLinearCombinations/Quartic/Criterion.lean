module

public import MaximalLinearCombinations.Descent
public import MaximalLinearCombinations.Evaluation
public import MaximalLinearCombinations.Factor
public import MaximalLinearCombinations.Quartic.Monomials
public import MaximalLinearCombinations.UpperBound

/-!
# The quartic criterion

Let `P` be a point with coordinates in an extension of degree seven of the finite field `k`, and
`Q` a point with coordinates in an extension of degree three.  Suppose that

* no nonzero conic over `k` passes through `P`,
* no nonzero line over `k` passes through `Q`,
* no nonzero cubic over `k` passes through both `P` and `Q`.

Then the quartics over `k` through `P` and `Q` form a good space of dimension five.

A quartic through `P` that is reducible over the algebraic closure has an irreducible factor
through `P` of degree at most three.  Such a factor has at most four conjugates, and `P` has
seven, so the factor passes through every conjugate of `P` and descends to a form over `k`
through `P`.  That excludes degree one and two.  A cubic factor is fixed by Frobenius up to a
unit, and so is the complementary line, and the point `Q` lies on one of them; either way descent
gives a form over `k` that the hypotheses exclude.

`mainStatement_four_of_points` then specialises to `P = (α, α³, 1)` and `Q = (β, β², 1)`, where
the three hypotheses become linear independence statements about powers of `α` and `β`.
-/

@[expose] public section

open MvPolynomial

namespace MaximalLinearCombinations

variable {k : Type*} [Field k] [Finite k]

variable {E₇ E₃ : Type*} [Field E₇] [Algebra k E₇] [FiniteDimensional k E₇] [Field E₃]
  [Algebra k E₃] [FiniteDimensional k E₃]

/-- **A cubic factor.** Let `G` be an irreducible cubic factor, over an algebraic extension `K`, of
a quartic `F` over `k`.  Suppose `G` vanishes at a point `P` fixed by the seventh power of
Frobenius, and `F` vanishes at a point `Q` fixed by its cube.  Then some nonzero cubic over `k`
vanishes at `P` and `Q`, or some nonzero line over `k` vanishes at `Q`. -/
private theorem exists_rational_of_cubic_factor {K : Type*} [Field K] [Algebra k K]
    [Algebra.IsAlgebraic k K] {F : MvPolynomial (Fin 3) k} (hF : F.IsHomogeneous 4) (hF0 : F ≠ 0)
    {G : MvPolynomial (Fin 3) K} (hG : Irreducible G) (hGF : G ∣ map (algebraMap k K) F)
    (hG3 : G.totalDegree = 3) {P Q : Fin 3 → K} (hPfix : ∀ i, (frob k K ^ 7) (P i) = P i)
    (hQfix : ∀ i, (frob k K ^ 3) (Q i) = Q i) (hGP : eval P G = 0) (hFQ : aeval Q F = 0) :
    (∃ G' : MvPolynomial (Fin 3) k, G' ≠ 0 ∧ G'.IsHomogeneous 3 ∧ aeval P G' = 0 ∧
      aeval Q G' = 0) ∨
    ∃ L' : MvPolynomial (Fin 3) k, L' ≠ 0 ∧ L'.IsHomogeneous 1 ∧ aeval Q L' = 0 := by
  have hFK0 : map (algebraMap k K) F ≠ 0 :=
    (map_ne_zero_iff _ (map_injective _ (algebraMap k K).injective)).mpr hF0
  have hFKh : (map (algebraMap k K) F).IsHomogeneous 4 := hF.map _
  obtain ⟨hGh, -⟩ := isHomogeneous_of_dvd hFKh hFK0 hGF
  -- `G` is fixed by Frobenius up to a unit, since it has no room for a second conjugate
  obtain ⟨r, hr0, hrd, hrass⟩ := exists_pow_polyConj_associated hF0 hG hGF (frob k K)
  rw [hF.totalDegree hF0, hG3] at hrd
  obtain rfl : r = 1 := by omega
  obtain ⟨L, hL⟩ := hGF
  have hL0 : L ≠ 0 := right_ne_zero_of_mul (hL ▸ hFK0)
  have hLh : L.IsHomogeneous 1 := by
    obtain ⟨-, hLh', hdeg⟩ := isHomogeneous_of_mul (hL ▸ hFKh) (hL ▸ hFK0)
    have : L.totalDegree = 1 := by omega
    exact this ▸ hLh'
  have hFQ' : eval Q (G * L) = 0 := by rw [← hL, eval_map_algebraMap, hFQ]
  rw [map_mul, mul_eq_zero] at hFQ'
  rcases hFQ' with hGQ | hLQ
  · -- the cubic passes through both points
    obtain ⟨G', hG'0, hG'h, hG'⟩ := exists_rational_form_of_associated hGh hG.ne_zero
      Nat.one_pos hrass {P, Q} (by
        rintro S (rfl | rfl)
        · exact ⟨hGP, 7, hPfix, Nat.coprime_one_left 7⟩
        · exact ⟨hGQ, 3, hQfix, Nat.coprime_one_left 3⟩)
    rw [hG3] at hG'h
    exact Or.inl ⟨G', hG'0, hG'h, hG' P (Or.inl rfl), hG' Q (Or.inr rfl)⟩
  · -- the complementary line passes through `Q`, and is fixed by Frobenius up to a unit
    have hLirr : Irreducible L := irreducible_of_isHomogeneous_one hLh hL0
    have hσL : Associated (polyConj (frob k K ^ 1) L) L := by
      have hσLirr := irreducible_polyConj (ι := Fin 3) (frob k K ^ 1) hLirr
      have hdvd : polyConj (frob k K ^ 1) L ∣ G * L := by
        have h' := map_dvd (polyConj (ι := Fin 3) (frob k K ^ 1)) (Dvd.intro_left G hL.symm)
        rwa [polyConj_map_algebraMap, hL] at h'
      rcases (irreducible_iff_prime.mp hσLirr).dvd_or_dvd hdvd with h1 | h1
      · exfalso
        have hass := hσLirr.associated_of_dvd hG h1
        have h2 := totalDegree_le_of_dvd_of_isDomain hass.symm.dvd hσLirr.ne_zero
        rw [totalDegree_polyConj, hLh.totalDegree hL0, hG3] at h2
        omega
      · exact hσLirr.associated_of_dvd hLirr h1
    obtain ⟨L', hL'0, hL'h, hL'⟩ := exists_rational_form_of_associated hLh hL0 Nat.one_pos hσL
      {Q} (by
        rintro S rfl
        exact ⟨hLQ, 3, hQfix, Nat.coprime_one_left 3⟩)
    exact Or.inr ⟨L', hL'0, hL'h, hL' Q rfl⟩

/-- A nonzero quartic over `k` through `P` and `Q` is geometrically irreducible. -/
theorem geomIrreducible_of_quartic_through (h7 : Module.finrank k E₇ = 7)
    (h3 : Module.finrank k E₃ = 3) {P : Fin 3 → E₇} {Q : Fin 3 → E₃}
    (H1 : ∀ G : MvPolynomial (Fin 3) k, G.IsHomogeneous 2 → aeval P G = 0 → G = 0)
    (H2 : ∀ G : MvPolynomial (Fin 3) k, G.IsHomogeneous 1 → aeval Q G = 0 → G = 0)
    (H3 : ∀ G : MvPolynomial (Fin 3) k, G.IsHomogeneous 3 → aeval P G = 0 → aeval Q G = 0 →
      G = 0)
    {F : MvPolynomial (Fin 3) k} (hF : F.IsHomogeneous 4) (hF0 : F ≠ 0) (hFP : aeval P F = 0)
    (hFQ : aeval Q F = 0) : GeomIrreducible F := by
  by_contra hirr
  set K := AlgebraicClosure k
  let f₇ : E₇ →ₐ[k] K := IsAlgClosed.lift
  let f₃ : E₃ →ₐ[k] K := IsAlgClosed.lift
  set PK : Fin 3 → K := fun i => f₇ (P i) with hPK
  set QK : Fin 3 → K := fun i => f₃ (Q i) with hQK
  have hPfix : ∀ i, (frob k K ^ 7) (PK i) = PK i := fun i => h7 ▸ frob_pow_finrank_apply k f₇ (P i)
  have hQfix : ∀ i, (frob k K ^ 3) (QK i) = QK i := fun i => h3 ▸ frob_pow_finrank_apply k f₃ (Q i)
  have hP_of : ∀ G : MvPolynomial (Fin 3) k, aeval PK G = 0 → aeval P G = 0 := fun G h =>
    (map_eq_zero f₇).mp (by rw [comp_aeval_apply]; exact h)
  have hQ_of : ∀ G : MvPolynomial (Fin 3) k, aeval QK G = 0 → aeval Q G = 0 := fun G h =>
    (map_eq_zero f₃).mp (by rw [comp_aeval_apply]; exact h)
  have hFPK : aeval PK F = 0 := by rw [hPK, ← comp_aeval_apply, hFP, map_zero]
  have hFQK : aeval QK F = 0 := by rw [hQK, ← comp_aeval_apply, hFQ, map_zero]
  obtain ⟨G, hG, hGF, hGP, hGd⟩ :=
    exists_irreducible_factor_of_not_geomIrreducible hF hF0 (by norm_num) hirr hFPK
  have hGpos := totalDegree_pos_of_irreducible hG
  by_cases hG3 : G.totalDegree = 3
  · rcases exists_rational_of_cubic_factor hF hF0 hG hGF hG3 hPfix hQfix hGP hFQK with
      ⟨G', hG'0, hG'h, hG'P, hG'Q⟩ | ⟨L', hL'0, hL'h, hL'Q⟩
    · exact hG'0 (H3 G' hG'h (hP_of G' hG'P) (hQ_of G' hG'Q))
    · exact hL'0 (H2 L' hL'h (hQ_of L' hL'Q))
  · -- a factor of degree one or two descends to a form over `k` through `P`
    obtain ⟨G', hG'0, hG'h, hG'P⟩ := exists_rational_form_of_irreducible_factor hF hF0 hG hGF
      (n := 7) hPfix (fun r hr0 hr => by
        have hr4 : r ≤ 4 := by nlinarith
        interval_cases r <;> decide) hGP
    have hG'P' := hP_of G' hG'P
    obtain h1 | h2 : G.totalDegree = 1 ∨ G.totalDegree = 2 := by omega
    · rw [h1] at hG'h
      have hconic : (G' * X 0).IsHomogeneous 2 := hG'h.mul (isHomogeneous_X k 0)
      have h0 := H1 _ hconic (by rw [map_mul, hG'P', zero_mul])
      exact hG'0 ((mul_eq_zero.mp h0).resolve_right (X_ne_zero 0))
    · rw [h2] at hG'h
      exact hG'0 (H1 G' hG'h hG'P')

/-- **The quartic criterion.** Under the three hypotheses on `P` and `Q`, the quartics over
`k` through both points form a good space of dimension five. -/
theorem mainStatement_four_of_hypotheses (h7 : Module.finrank k E₇ = 7)
    (h3 : Module.finrank k E₃ = 3) {P : Fin 3 → E₇} {Q : Fin 3 → E₃}
    (H1 : ∀ G : MvPolynomial (Fin 3) k, G.IsHomogeneous 2 → aeval P G = 0 → G = 0)
    (H2 : ∀ G : MvPolynomial (Fin 3) k, G.IsHomogeneous 1 → aeval Q G = 0 → G = 0)
    (H3 : ∀ G : MvPolynomial (Fin 3) k, G.IsHomogeneous 3 → aeval P G = 0 → aeval Q G = 0 →
      G = 0) : MainStatement k 4 := by
  let φ : MvPolynomial (Fin 3) k →ₗ[k] E₇ × E₃ :=
    (aeval P : MvPolynomial (Fin 3) k →ₐ[k] E₇).toLinearMap.prod
      (aeval Q : MvPolynomial (Fin 3) k →ₐ[k] E₃).toLinearMap
  let W : Submodule k (MvPolynomial (Fin 3) k) :=
    homogeneousSubmodule (Fin 3) k 4 ⊓ LinearMap.ker φ
  have hW : IsGoodSpace 4 W := ⟨inf_le_left, fun F hF hF0 => by
    have hker : φ F = 0 := hF.2
    exact geomIrreducible_of_quartic_through h7 h3 H1 H2 H3 hF.1 hF0
      (congrArg Prod.fst hker) (congrArg Prod.snd hker)⟩
  refine mainStatement_iff.mpr ⟨⟨W, hW, ?_⟩, fun W' hW' => hW'.finrank_le_maxDim (by norm_num)⟩
  have h1 : (4 + 2).choose 2 ≤ Module.finrank k W + Module.finrank k (E₇ × E₃) :=
    finrank_homogeneousSubmodule_inf_ker_ge 4 φ
  have h2 : Module.finrank k W ≤ 4 + 1 := hW.finrank_le (by norm_num)
  have h4 : (4 + 2).choose 2 = 15 := by decide
  rw [Module.finrank_prod, h7, h3] at h1
  rw [maxDim_of_two_le (by norm_num)]
  omega

end MaximalLinearCombinations
