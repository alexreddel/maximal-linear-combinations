module

public import MaximalLinearCombinations.Conjugation
public import MaximalLinearCombinations.Frobenius

/-!
# Descent from the algebraic closure to the finite base field

Let `k` be a finite field and `K` an algebraic extension, with Frobenius automorphism
`frob k K`.

* `exists_rational_mem_of_frob_stable`: a nonzero `K`-space of polynomials that is stable under
  Frobenius conjugation contains a nonzero polynomial with coefficients in `k`.
* `exists_rational_form_of_irreducible_factor`: the main tool for the constructions.  If an
  irreducible factor `G` over `K` of a form `F` over `k` vanishes at a point `P` fixed by the
  `n`-th power of Frobenius, and `n` is coprime to every possible period of `G`, then there is a
  nonzero form over `k`, of the same degree as `G`, vanishing at `P`.
-/

@[expose] public section

open MvPolynomial

namespace MaximalLinearCombinations

variable {k : Type*} [Field k] [Finite k] {K : Type*} [Field K] [Algebra k K]
  [Algebra.IsAlgebraic k K] {ι : Type*}

/-- A polynomial fixed by Frobenius conjugation has coefficients in the base field. -/
theorem exists_map_eq_of_polyConj_frob_eq {G : MvPolynomial ι K}
    (h : polyConj (frob k K) G = G) : ∃ G' : MvPolynomial ι k, map (algebraMap k K) G' = G := by
  have hmem : G ∈ Set.range (map (algebraMap k K)) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.mp (by exact_mod_cast hc)
    rw [← frob_apply_eq_self_iff, ← coeff_polyConj, h]
  exact hmem

omit [Finite k] [Algebra.IsAlgebraic k K] in
/-- A nonzero space of polynomials over `K` that is stable under conjugation by an automorphism
`τ` contains a nonzero polynomial fixed by that conjugation.

The proof takes a nonzero member with the fewest monomials, scales one coefficient to `1`, and
observes that its conjugate minus itself has fewer monomials, hence vanishes. -/
theorem exists_fixed_mem_of_stable (τ : K ≃ₐ[k] K) (V : Submodule K (MvPolynomial ι K))
    (hV : V ≠ ⊥) (hstable : ∀ G ∈ V, polyConj τ G ∈ V) :
    ∃ G ∈ V, G ≠ 0 ∧ polyConj τ G = G := by
  classical
  obtain ⟨G, hGV, hG0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV
  suffices H : ∀ n, ∀ G ∈ V, G ≠ 0 → G.support.card = n →
      ∃ G ∈ V, G ≠ 0 ∧ polyConj τ G = G from H _ G hGV hG0 rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro G hGV hG0 hn
    obtain ⟨m₀, hm₀⟩ := ne_zero_iff.mp hG0
    set G₁ := (G.coeff m₀)⁻¹ • G with hG₁
    have hG₁V : G₁ ∈ V := V.smul_mem _ hGV
    have hG₁0 : G₁ ≠ 0 := smul_ne_zero (inv_ne_zero hm₀) hG0
    have hcoeff : G₁.coeff m₀ = 1 := by
      rw [hG₁, coeff_smul, smul_eq_mul, inv_mul_cancel₀ hm₀]
    have hsupp : G₁.support = G.support := support_smul_eq (inv_ne_zero hm₀) G
    set H := polyConj τ G₁ - G₁ with hH
    have hHV : H ∈ V := V.sub_mem (hstable _ hG₁V) hG₁V
    by_cases hH0 : H = 0
    · exact ⟨G₁, hG₁V, hG₁0, sub_eq_zero.mp hH0⟩
    · have hsub : H.support ⊆ G₁.support.erase m₀ := by
        intro m hm
        rw [mem_support_iff, hH, coeff_sub, coeff_polyConj] at hm
        rw [Finset.mem_erase, mem_support_iff]
        refine ⟨fun hmm => hm ?_, fun h0 => hm ?_⟩
        · rw [hmm, hcoeff, map_one, sub_self]
        · rw [h0, map_zero, sub_self]
      have hlt : H.support.card < n := by
        calc H.support.card ≤ (G₁.support.erase m₀).card := Finset.card_le_card hsub
          _ < G₁.support.card :=
            Finset.card_erase_lt_of_mem (mem_support_iff.mpr (by rw [hcoeff]; exact one_ne_zero))
          _ = n := by rw [hsupp, hn]
      exact ih _ hlt H hHV hH0 rfl

/-- **Descent.** A nonzero space of polynomials over `K` that is stable under Frobenius
conjugation contains a nonzero polynomial with coefficients in `k`. -/
theorem exists_rational_mem_of_frob_stable (V : Submodule K (MvPolynomial ι K)) (hV : V ≠ ⊥)
    (hstable : ∀ G ∈ V, polyConj (frob k K) G ∈ V) :
    ∃ G' : MvPolynomial ι k, G' ≠ 0 ∧ map (algebraMap k K) G' ∈ V := by
  obtain ⟨G, hGV, hG0, hGσ⟩ := exists_fixed_mem_of_stable (frob k K) V hV hstable
  obtain ⟨G', hG'⟩ := exists_map_eq_of_polyConj_frob_eq hGσ
  exact ⟨G', fun h0 => hG0 (by rw [← hG', h0, map_zero]), hG' ▸ hGV⟩

/-- A nonzero polynomial over `K` that Frobenius conjugation fixes up to a unit is, up to a unit,
a polynomial with coefficients in `k`. -/
theorem exists_map_associated_of_polyConj_frob_associated {G : MvPolynomial ι K} (hG0 : G ≠ 0)
    (h : Associated (polyConj (frob k K) G) G) :
    ∃ G' : MvPolynomial ι k, Associated (map (algebraMap k K) G') G := by
  have hstable : ∀ H ∈ Submodule.span K {G}, polyConj (frob k K) H ∈ Submodule.span K {G} := by
    intro H hH
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hH
    obtain ⟨u, hu⟩ := h.symm
    obtain ⟨a, -, ha⟩ := isUnit_iff_eq_C_of_isReduced.mp u.isUnit
    refine Submodule.mem_span_singleton.mpr ⟨frob k K c * a, ?_⟩
    rw [show c • G = C c * G from smul_eq_C_mul _ _, map_mul, polyConj_C, ← hu, ha,
      smul_eq_C_mul, C_mul]
    ring
  have hV : Submodule.span K {G} ≠ ⊥ := fun hbot =>
    hG0 ((Submodule.span_singleton_eq_bot).mp hbot)
  obtain ⟨G', hG'0, hG'V⟩ := exists_rational_mem_of_frob_stable _ hV hstable
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hG'V
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hc
    exact hG'0 (map_injective _ (algebraMap k K).injective (by rw [← hc, map_zero]))
  refine ⟨G', Associated.symm ⟨((isUnit_iff_ne_zero.mpr hc0).map C).unit, ?_⟩⟩
  rw [IsUnit.unit_spec, ← hc, smul_eq_C_mul, mul_comm]

/-- **Descent through points.** Let `G` be a nonzero form of degree `e` over `K` that the `r`-th
power of Frobenius fixes up to a unit, with `r ≥ 1`.  Let `S` be a set of points at which `G`
vanishes, each fixed by a power of Frobenius whose exponent is coprime to `r`.  Then there is a
nonzero form of degree `e` over `k` that vanishes at every point of `S`. -/
theorem exists_rational_form_of_associated {G : MvPolynomial ι K} {e : ℕ}
    (hGh : G.IsHomogeneous e) (hG0 : G ≠ 0) {r : ℕ} (hr0 : 0 < r)
    (hr : Associated (polyConj (frob k K ^ r) G) G) (S : Set (ι → K))
    (hS : ∀ P ∈ S, eval P G = 0 ∧
      ∃ n, (∀ i, (frob k K ^ n) (P i) = P i) ∧ Nat.Coprime r n) :
    ∃ G' : MvPolynomial ι k, G' ≠ 0 ∧ G'.IsHomogeneous e ∧ ∀ P ∈ S, aeval P G' = 0 := by
  let V : Submodule K (MvPolynomial ι K) :=
    { carrier := {H | H.IsHomogeneous e ∧
        ∀ P ∈ S, ∀ j, eval P (polyConj (frob k K ^ j) H) = 0}
      add_mem' := fun ha hb =>
        ⟨ha.1.add hb.1, fun P hP j => by rw [map_add, map_add, ha.2 P hP j, hb.2 P hP j, add_zero]⟩
      zero_mem' := ⟨isHomogeneous_zero _ _ _, fun P _ j => by rw [map_zero, map_zero]⟩
      smul_mem' := fun c H hH => by
        refine ⟨?_, fun P hP j => ?_⟩
        · rw [smul_eq_C_mul]
          exact hH.1.C_mul c
        · rw [smul_eq_C_mul, map_mul, map_mul, hH.2 P hP j, mul_zero] }
  have hGV : G ∈ V := ⟨hGh, fun P hP j => by
    obtain ⟨hGP, n, hPn, hcop⟩ := hS P hP
    exact eval_polyConj_pow_eq_zero hr0 hr hPn hcop hGP j⟩
  have hV : V ≠ ⊥ := fun h => hG0 ((Submodule.eq_bot_iff V).mp h G hGV)
  have hstable : ∀ H ∈ V, polyConj (frob k K) H ∈ V := fun H hH =>
    ⟨isHomogeneous_polyConj _ hH.1, fun P hP j => by
      rw [← polyConj_mul, ← pow_succ]
      exact hH.2 P hP (j + 1)⟩
  obtain ⟨G', hG'0, hG'V⟩ := exists_rational_mem_of_frob_stable V hV hstable
  refine ⟨G', hG'0, IsHomogeneous.of_map (algebraMap k K).injective hG'V.1, fun P hP => ?_⟩
  have h0 := hG'V.2 P hP 0
  rwa [pow_zero, polyConj_one, eval_map, ← aeval_def] at h0

/-- **The main tool.** Let `F` be a nonzero form of degree `d` over the finite field `k`, and `G`
an irreducible factor of `F` over the algebraic extension `K`.  Let `P` be a point of `K` fixed
by the `n`-th power of Frobenius at which `G` vanishes.  If `n` is coprime to every `r ≥ 1` with
`r * deg G ≤ d`, then there is a nonzero form over `k`, of the same degree as `G`, that vanishes
at `P`. -/
theorem exists_rational_form_of_irreducible_factor {F : MvPolynomial ι k} {d : ℕ}
    (hF : F.IsHomogeneous d) (hF0 : F ≠ 0) {G : MvPolynomial ι K} (hG : Irreducible G)
    (hGF : G ∣ map (algebraMap k K) F) {P : ι → K} {n : ℕ}
    (hP : ∀ i, (frob k K ^ n) (P i) = P i)
    (hcop : ∀ r, 0 < r → r * G.totalDegree ≤ d → Nat.Coprime r n) (hGP : eval P G = 0) :
    ∃ G' : MvPolynomial ι k, G' ≠ 0 ∧ G'.IsHomogeneous G.totalDegree ∧ aeval P G' = 0 := by
  have hFK0 : map (algebraMap k K) F ≠ 0 :=
    (map_ne_zero_iff _ (map_injective _ (algebraMap k K).injective)).mpr hF0
  obtain ⟨hGh, -⟩ := isHomogeneous_of_dvd (hF.map _) hFK0 hGF
  obtain ⟨r, hr0, hrd, hrass⟩ := exists_pow_polyConj_associated hF0 hG hGF (frob k K)
  rw [hF.totalDegree hF0] at hrd
  obtain ⟨G', hG'0, hG'h, hG'P⟩ := exists_rational_form_of_associated hGh hG.ne_zero hr0 hrass {P}
    (fun P' hP' => by
      rw [Set.mem_singleton_iff] at hP'
      subst hP'
      exact ⟨hGP, n, hP, hcop r hr0 hrd⟩)
  exact ⟨G', hG'0, hG'h, hG'P P rfl⟩

end MaximalLinearCombinations
