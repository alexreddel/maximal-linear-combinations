module

public import MaximalLinearCombinations.Descent
public import MaximalLinearCombinations.Factor

/-!
# What can go wrong for a form through a point

Let `P` be a point with coordinates in a finite extension `E` of the finite field `k`, and `F` a
nonzero form over `k` of degree `m ≥ 1` vanishing at `P`.  Then one of the following holds:

* `F` is geometrically irreducible;
* some nonzero form over `k` of smaller positive degree vanishes at `P`;
* for some `g ≥ 2` dividing the degree of `E` and some `e ≥ 1` with `g e ≤ m`, a nonzero form of
  degree `e` with coefficients in the subfield of `E` with `q ^ g` elements vanishes at `P`.

An irreducible factor `G` through `P` over the algebraic closure is fixed up to a unit by
the `r`-th power of Frobenius for some `r` with `r deg G ≤ m`.  If `r` is coprime to the degree
`n` of `E`, descent gives a form over `k` through `P`.  Otherwise, with `g = gcd r n`, the same
argument for the `g`-th power of Frobenius gives a form through `P` whose coefficients are fixed
by that power.  In particular Bézout's theorem is not needed.
-/

@[expose] public section

open MvPolynomial

namespace MaximalLinearCombinations

variable (k : Type*) [Field k] {E : Type*} [Field E]

/-- A polynomial over `E` all of whose coefficients are fixed by the `g`-th power of the
Frobenius of `k`, that is, lie in the subfield with `(#k) ^ g` elements. -/
def IsFrobFixed (g : ℕ) (H : MvPolynomial (Fin 3) E) : Prop :=
  ∀ c, H.coeff c ^ Nat.card k ^ g = H.coeff c

variable {k} [Finite k] [Algebra k E] [FiniteDimensional k E]

/-- **The three possibilities for a form through a point.** -/
theorem geomIrreducible_or_lower_or_subfield {P : Fin 3 → E} {F : MvPolynomial (Fin 3) k} {m : ℕ}
    (hF : F.IsHomogeneous m) (hF0 : F ≠ 0) (hm : m ≠ 0) (hFP : aeval P F = 0) :
    GeomIrreducible F ∨
      (∃ e, 0 < e ∧ e < m ∧ ∃ G' : MvPolynomial (Fin 3) k,
        G' ≠ 0 ∧ G'.IsHomogeneous e ∧ aeval P G' = 0) ∨
      ∃ g e, 2 ≤ g ∧ g ∣ Module.finrank k E ∧ 0 < e ∧ g * e ≤ m ∧
        ∃ H : MvPolynomial (Fin 3) E, H ≠ 0 ∧ H.IsHomogeneous e ∧ IsFrobFixed k g H ∧
          eval P H = 0 := by
  by_cases hirr : GeomIrreducible F
  · exact Or.inl hirr
  refine Or.inr ?_
  set K := AlgebraicClosure k
  set σ := frob k K
  let f : E →ₐ[k] K := IsAlgClosed.lift
  set n := Module.finrank k E with hn
  set PK : Fin 3 → K := fun i => f (P i) with hPK
  have hPfix : ∀ i, (σ ^ n) (PK i) = PK i := fun i => frob_pow_finrank_apply k f (P i)
  have hFPK : aeval PK F = 0 := by rw [hPK, ← comp_aeval_apply, hFP, map_zero]
  have hFK0 : map (algebraMap k K) F ≠ 0 :=
    (map_ne_zero_iff _ (map_injective _ (algebraMap k K).injective)).mpr hF0
  obtain ⟨G, hG, hGF, hGP, hGd⟩ :=
    exists_irreducible_factor_of_not_geomIrreducible hF hF0 hm hirr hFPK
  have hGpos := totalDegree_pos_of_irreducible hG
  obtain ⟨hGh, -⟩ := isHomogeneous_of_dvd (hF.map _) hFK0 hGF
  obtain ⟨r, hr0, hrd, hrass⟩ := exists_pow_polyConj_associated hF0 hG hGF σ
  rw [hF.totalDegree hF0] at hrd
  by_cases hcop : Nat.Coprime r n
  · -- descent to `k`
    obtain ⟨G', hG'0, hG'h, hG'⟩ := exists_rational_form_of_associated hGh hG.ne_zero hr0 hrass
      {PK} (by
        rintro S rfl
        exact ⟨hGP, n, hPfix, hcop⟩)
    refine Or.inl ⟨G.totalDegree, hGpos, hGd, G', hG'0, hG'h, ?_⟩
    exact (map_eq_zero f).mp (by rw [comp_aeval_apply]; exact hG' PK rfl)
  · -- descent to the subfield fixed by the `g`-th power of Frobenius
    refine Or.inr ?_
    set g := Nat.gcd r n
    have hgpos : 0 < g := Nat.gcd_pos_of_pos_left n hr0
    have hg2 : 2 ≤ g := by
      have : g ≠ 1 := hcop
      omega
    have hr' : g * (r / g) = r := Nat.mul_div_cancel' (Nat.gcd_dvd_left r n)
    have hn' : g * (n / g) = n := Nat.mul_div_cancel' (Nat.gcd_dvd_right r n)
    have hcop' : Nat.Coprime (r / g) (n / g) := Nat.coprime_div_gcd_div_gcd hgpos
    have hr'0 : 0 < r / g := Nat.div_pos (Nat.le_of_dvd hr0 (Nat.gcd_dvd_left r n)) hgpos
    set τ := σ ^ g with hτ
    have hτr : Associated (polyConj (τ ^ (r / g)) G) G := by rwa [hτ, ← pow_mul, hr']
    have hτP : ∀ i, (τ ^ (n / g)) (PK i) = PK i := fun i => by
      rw [hτ, ← pow_mul, hn']
      exact hPfix i
    have hvan := eval_polyConj_pow_eq_zero hr'0 hτr hτP hcop' hGP
    let V : Submodule K (MvPolynomial (Fin 3) K) :=
      { carrier := {H | H.IsHomogeneous G.totalDegree ∧
          ∀ j, eval PK (polyConj (τ ^ j) H) = 0}
        add_mem' := fun ha hb =>
          ⟨ha.1.add hb.1, fun j => by rw [map_add, map_add, ha.2 j, hb.2 j, add_zero]⟩
        zero_mem' := ⟨isHomogeneous_zero _ _ _, fun j => by rw [map_zero, map_zero]⟩
        smul_mem' := fun c H hH => by
          refine ⟨?_, fun j => ?_⟩
          · rw [smul_eq_C_mul]
            exact hH.1.C_mul c
          · rw [smul_eq_C_mul, map_mul, map_mul, hH.2 j, mul_zero] }
    have hGV : G ∈ V := ⟨hGh, hvan⟩
    have hV : V ≠ ⊥ := fun h => hG.ne_zero ((Submodule.eq_bot_iff V).mp h G hGV)
    have hstable : ∀ H ∈ V, polyConj τ H ∈ V := fun H hH =>
      ⟨isHomogeneous_polyConj _ hH.1, fun j => by
        rw [← polyConj_mul, ← pow_succ]
        exact hH.2 (j + 1)⟩
    obtain ⟨H, hHV, hH0, hHτ⟩ := exists_fixed_mem_of_stable τ V hV hstable
    have hcoef : ∀ c, τ (H.coeff c) = H.coeff c := fun c => by rw [← coeff_polyConj, hHτ]
    have hrange : H ∈ Set.range (map (f : E →+* K)) := by
      rw [mem_range_map_iff_coeffs_subset]
      intro x hx
      obtain ⟨c, -, rfl⟩ := mem_coeffs_iff.mp (by exact_mod_cast hx)
      refine mem_range_of_frob_pow_finrank_apply_eq k f ?_
      rw [← hn, ← hn', pow_mul, ← hτ, AlgEquiv.coe_pow]
      exact Function.IsFixedPt.iterate (hcoef c) _
    obtain ⟨HE, rfl⟩ := hrange
    have hfinj : Function.Injective (f : E →+* K) := RingHom.injective _
    refine ⟨g, G.totalDegree, hg2, Nat.gcd_dvd_right r n, hGpos, ?_, HE, ?_, ?_, ?_, ?_⟩
    · exact (Nat.mul_le_mul_right _ (Nat.le_of_dvd hr0 (Nat.gcd_dvd_left r n))).trans hrd
    · rintro rfl
      exact hH0 (map_zero _)
    · exact IsHomogeneous.of_map hfinj hHV.1
    · intro c
      apply hfinj
      have h1 := hcoef c
      rw [coeff_map, hτ, frob_pow_apply] at h1
      rw [map_pow]
      exact h1
    · apply hfinj
      have h0 := hHV.2 0
      rw [pow_zero, polyConj_one, eval_map] at h0
      rw [map_zero, eval₂_comp]
      exact h0

end MaximalLinearCombinations
