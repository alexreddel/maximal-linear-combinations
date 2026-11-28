module

public import MaximalLinearCombinations.Extension
public import MaximalLinearCombinations.Quartic.Points
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Quartics over fields with at least eight elements

Over a finite field `k` with at least eight elements there are points `P = (α, α³, 1)` and
`Q = (β, β², 1)` satisfying the quartic criterion.

We fix `α` of degree seven and count the bad choices of `β` in the cubic extension `E₃`.  The
cubics through `P` correspond to a three-dimensional space of coefficient vectors `c`.  For each
nonzero such `c` the polynomial `∑ c_m X ^ (a + 2 b)`, of degree at most six, is nonzero, so it
has at most six roots.  Counting pairs `(β, c)` up to scalars shows that the bad `β` number at most
`6 (q² + q + 1)`, which is less than the `q³ - q` elements of `E₃` outside `k` once `q ≥ 8`.
-/

@[expose] public section

namespace MaximalLinearCombinations

variable {k : Type*} [Field k]

/-- The restriction of the cubic with coefficients `c` to the curve `(t, t², 1)`. -/
noncomputable def cubicPoly (c : Fin 10 → k) : Polynomial k :=
  ∑ m, Polynomial.C (c m) * Polynomial.X ^ (cubicA m + 2 * cubicB m)

theorem natDegree_cubicPoly_le (c : Fin 10 → k) : (cubicPoly c).natDegree ≤ 6 :=
  Polynomial.natDegree_sum_le_of_forall_le _ _ fun m _ =>
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by revert m; decide)

theorem aeval_cubicPoly {E : Type*} [CommRing E] [Algebra k E] (β : E) (c : Fin 10 → k) :
    Polynomial.aeval β (cubicPoly c) = ∑ m, c m • β ^ (cubicA m + 2 * cubicB m) := by
  simp [cubicPoly, Algebra.smul_def]

theorem cubicPoly_smul (a : k) (c : Fin 10 → k) :
    cubicPoly (a • c) = Polynomial.C a * cubicPoly c := by
  simp [cubicPoly, Finset.mul_sum, mul_assoc]

/-- If `1, α, …, α⁶` are linearly independent over `k`, a combination of them with coefficients
in `k` vanishes only if all the coefficients do. -/
theorem coeffs_zero_seven {E : Type*} [Field E] [Algebra k E] {α : E}
    (hα : LinearIndependent k fun i : Fin 7 => α ^ (i : ℕ)) {c₀ c₁ c₂ c₃ c₄ c₅ c₆ : k}
    (h : algebraMap k E c₀ + algebraMap k E c₁ * α + algebraMap k E c₂ * α ^ 2 +
      algebraMap k E c₃ * α ^ 3 + algebraMap k E c₄ * α ^ 4 + algebraMap k E c₅ * α ^ 5 +
      algebraMap k E c₆ * α ^ 6 = 0) :
    c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 ∧ c₄ = 0 ∧ c₅ = 0 ∧ c₆ = 0 := by
  have h' := Fintype.linearIndependent_iff.mp hα ![c₀, c₁, c₂, c₃, c₄, c₅, c₆]
    (by simpa [Fin.sum_univ_seven, Algebra.smul_def] using h)
  exact ⟨h' 0, h' 1, h' 2, h' 3, h' 4, h' 5, h' 6⟩

/-- If `1, β, β²` are linearly independent over `k`, a combination of them with coefficients in
`k` vanishes only if all the coefficients do. -/
theorem coeffs_zero_three {E : Type*} [Field E] [Algebra k E] {β : E}
    (hβ : LinearIndependent k fun i : Fin 3 => β ^ (i : ℕ)) {c₀ c₁ c₂ : k}
    (h : algebraMap k E c₀ + algebraMap k E c₁ * β + algebraMap k E c₂ * β ^ 2 = 0) :
    c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 := by
  have h' := Fintype.linearIndependent_iff.mp hβ ![c₀, c₁, c₂]
    (by simpa [Fin.sum_univ_three, Algebra.smul_def] using h)
  exact ⟨h' 0, h' 1, h' 2⟩

set_option linter.flexible false in
/-- A cubic through `P = (α, α³, 1)` whose restriction to the curve `(t, t², 1)` vanishes
identically is zero. -/
theorem eq_zero_of_cubicPoly_eq_zero {E : Type*} [Field E] [Algebra k E] {α : E}
    (hα : LinearIndependent k fun i : Fin 7 => α ^ (i : ℕ)) {c : Fin 10 → k}
    (h1 : ∑ m, c m • α ^ (cubicA m + 3 * cubicB m) = 0) (h2 : cubicPoly c = 0) : c = 0 := by
  have h2' : ∑ m, c m • α ^ (cubicA m + 2 * cubicB m) = 0 := by
    rw [← aeval_cubicPoly, h2, map_zero]
  simp [Fin.sum_univ_succ, cubicA, cubicB, Algebra.smul_def] at h1 h2'
  obtain ⟨e9, e5, e28, e04, e17, e3, e6⟩ := coeffs_zero_seven hα (c₀ := c 9) (c₁ := c 5)
    (c₂ := c 2 + c 8) (c₃ := c 0 + c 4) (c₄ := c 1 + c 7) (c₅ := c 3) (c₆ := c 6)
    (by simp only [map_add]; linear_combination h2')
  have a3 : algebraMap k E (c 3) = 0 := by rw [e3, map_zero]
  have a6 : algebraMap k E (c 6) = 0 := by rw [e6, map_zero]
  obtain ⟨-, -, f2, -, f4, f1, f7⟩ := coeffs_zero_seven hα (c₀ := c 9) (c₁ := c 5)
    (c₂ := c 2) (c₃ := c 0 + c 8) (c₄ := c 4) (c₅ := c 1) (c₆ := c 7)
    (by simp only [map_add]; linear_combination h1 - α ^ 7 * a3 - α ^ 9 * a6)
  have g0 : c 0 = 0 := by linear_combination e04 - f4
  have g8 : c 8 = 0 := by linear_combination e28 - f2
  funext m
  fin_cases m <;> simp [g0, f1, f2, e3, f4, e5, e6, f7, g8, e9]

section Count

variable {E₇ E₃ : Type*} [Field E₇] [Algebra k E₇] [Field E₃] [Algebra k E₃]

variable (k) in
/-- Evaluation at `P = (α, α³, 1)` of the cubic with coefficient vector `c`. -/
private noncomputable def evalP (α : E₇) : (Fin 10 → k) →ₗ[k] E₇ :=
  Fintype.linearCombination k fun m => α ^ (cubicA m + 3 * cubicB m)

private theorem evalP_apply (α : E₇) (c : Fin 10 → k) :
    evalP k α c = ∑ m, c m • α ^ (cubicA m + 3 * cubicB m) :=
  Fintype.linearCombination_apply k _ c

/-- If `α` has degree seven, the cubics through `P = (α, α³, 1)` form a space of dimension
three. -/
private theorem finrank_ker_evalP [FiniteDimensional k E₇] (h7 : Module.finrank k E₇ = 7)
    {α : E₇} (hα : LinearIndependent k fun i : Fin 7 => α ^ (i : ℕ)) :
    Module.finrank k (LinearMap.ker (evalP k α)) = 3 := by
  have hsurj : LinearMap.range (evalP k α) = ⊤ := by
    rw [eq_top_iff, ← hα.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, h7]),
      Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine ⟨Pi.single (![9, 5, 2, 0, 4, 1, 7] i) 1, ?_⟩
    rw [evalP_apply]
    fin_cases i <;> simp [cubicA, cubicB, Pi.single_apply]
  have h := (evalP k α).finrank_range_add_finrank_ker
  rw [hsurj, finrank_top, h7, Module.finrank_fin_fun] at h
  omega

/-- **Counting.** If `α` has degree seven and `k` has at least eight elements, then some `β` in
the cubic extension `E₃`, outside `k`, lies on the restriction `cubicPoly c` of no nonzero cubic
`c` through `P = (α, α³, 1)`.

Each nonzero `c` through `P` has at most six such roots `β`, and each bad `β` is a root for
`q - 1` scalar multiples of some `c`; so there are at most `6 (q³ - 1) / (q - 1)` bad `β`, fewer
than the `q³ - q` elements of `E₃` outside `k`. -/
private theorem exists_good_beta [Finite k] [FiniteDimensional k E₇] [FiniteDimensional k E₃]
    (hq : 8 ≤ Nat.card k) (h7 : Module.finrank k E₇ = 7) (h3 : Module.finrank k E₃ = 3)
    {α : E₇} (hα : LinearIndependent k fun i : Fin 7 => α ^ (i : ℕ)) :
    ∃ β : E₃, β ∉ (algebraMap k E₃).range ∧
      ∀ c, evalP k α c = 0 → Polynomial.aeval β (cubicPoly c) = 0 → c = 0 := by
  classical
  have := Fintype.ofFinite k
  have : Finite E₃ := Module.finite_of_finite k
  have := Fintype.ofFinite E₃
  rw [Nat.card_eq_fintype_card] at hq
  -- the finite sets to count
  let r : E₃ → (Fin 10 → k) → Prop := fun β c => Polynomial.aeval β (cubicPoly c) = 0
  let t : Finset (Fin 10 → k) := Finset.univ.filter fun c => evalP k α c = 0 ∧ c ≠ 0
  let s : Finset E₃ := Finset.univ.filter fun β => ∃ c ∈ t, r β c
  have htmem : ∀ c, c ∈ t ↔ evalP k α c = 0 ∧ c ≠ 0 := fun c => by simp [t]
  have ht : t.card + 1 = Fintype.card k ^ 3 := by
    have hcoe : ((insert 0 t : Finset (Fin 10 → k)) : Set (Fin 10 → k)) =
        LinearMap.ker (evalP k α) := by
      ext c
      by_cases hc : c = 0 <;> simp [hc, htmem]
    have h0 : (0 : Fin 10 → k) ∉ t := fun h => ((htmem 0).mp h).2 rfl
    rw [← Finset.card_insert_of_notMem h0, ← Set.ncard_coe_finset, hcoe,
      ← Nat.card_eq_fintype_card (α := k), ← finrank_ker_evalP h7 hα,
      ← Module.natCard_eq_pow_finrank]
    rfl
  have hdc : s.card * (Fintype.card k - 1) ≤ t.card * 6 := by
    refine Finset.card_mul_le_card_mul r (fun β hβ => ?_) (fun c hc => ?_)
    · -- each bad `β` is a root for all nonzero multiples of a coefficient vector
      obtain ⟨c₀, hc₀t, hc₀⟩ := (Finset.mem_filter.mp hβ).2
      obtain ⟨hLc₀, hc₀0⟩ := (htmem c₀).mp hc₀t
      rw [← Fintype.card_units, ← Finset.card_univ]
      refine Finset.card_le_card_of_injOn (fun u : kˣ => (u : k) • c₀) (fun u _ => ?_)
        (fun u _ v _ huv => ?_)
      · refine Finset.mem_filter.mpr ⟨(htmem _).mpr ⟨?_, ?_⟩, ?_⟩
        · rw [map_smul, hLc₀, smul_zero]
        · exact smul_ne_zero u.ne_zero hc₀0
        · change Polynomial.aeval β (cubicPoly ((u : k) • c₀)) = 0
          rw [cubicPoly_smul, map_mul, hc₀, mul_zero]
      · obtain ⟨m, hm⟩ := Function.ne_iff.mp hc₀0
        have h := congrFun huv m
        simp only [Pi.smul_apply, smul_eq_mul] at h
        exact Units.ext (mul_right_cancel₀ hm h)
    · -- each coefficient vector has at most six roots
      obtain ⟨hLc, hc0⟩ := (htmem c).mp hc
      have hp0 : cubicPoly c ≠ 0 := fun h0 =>
        hc0 (eq_zero_of_cubicPoly_eq_zero hα (by rw [← evalP_apply]; exact hLc) h0)
      have hmap0 : (cubicPoly c).map (algebraMap k E₃) ≠ 0 :=
        (Polynomial.map_ne_zero_iff (algebraMap k E₃).injective).mpr hp0
      have hsub : (s.bipartiteBelow r c).val ⊆ ((cubicPoly c).map (algebraMap k E₃)).roots := by
        intro β hβ
        have hr : r β c := (Finset.mem_filter.mp (Finset.mem_val.mp hβ)).2
        rw [Polynomial.mem_roots hmap0, Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap]
        exact hr
      exact (Polynomial.card_le_degree_of_subset_roots hsub).trans
        ((Polynomial.natDegree_map_le).trans (natDegree_cubicPoly_le c))
  -- a good `β` exists
  have hE₃ : Fintype.card E₃ = Fintype.card k ^ 3 := by
    rw [Module.card_eq_pow_finrank (K := k) (V := E₃), h3]
  obtain ⟨β, hβk, hβs⟩ : ∃ β : E₃, β ∉ (algebraMap k E₃).range ∧ β ∉ s := by
    by_contra hcon
    push Not at hcon
    have hcover : (Finset.univ : Finset E₃) ⊆ Finset.univ.image (algebraMap k E₃) ∪ s := by
      intro β _
      by_cases hβ : β ∈ (algebraMap k E₃).range
      · obtain ⟨a, rfl⟩ := hβ
        exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))
      · exact Finset.mem_union_right _ (hcon β hβ)
    have hcard := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
    have himg : (Finset.univ.image (algebraMap k E₃)).card ≤ Fintype.card k :=
      Finset.card_image_le.trans (by rw [Finset.card_univ])
    rw [Finset.card_univ, hE₃] at hcard
    obtain ⟨n, hn⟩ : ∃ n, Fintype.card k = n + 8 := ⟨_, (Nat.sub_add_cancel hq).symm⟩
    rw [hn] at hdc ht hcard himg
    have h3' : (n + 8) ^ 3 ≤ n + 8 + s.card := by omega
    have h4 := Nat.mul_le_mul_right (n + 7) h3'
    have h1 : s.card * (n + 7) ≤ t.card * 6 := by simpa using hdc
    nlinarith [h4, h1, ht, Nat.zero_le (n ^ 4), Nat.zero_le (n ^ 3), Nat.zero_le (n ^ 2)]
  refine ⟨β, hβk, fun c h1 h2 => ?_⟩
  by_contra hne
  exact hβs (Finset.mem_filter.mpr ⟨Finset.mem_univ _, c, (htmem c).mpr ⟨h1, hne⟩, h2⟩)

end Count

/-- **Quartics over large fields.** Over a finite field with at least eight elements, the main
statement holds in degree four. -/
theorem mainStatement_four_of_card_ge (k : Type*) [Field k] [Finite k] (hq : 8 ≤ Nat.card k) :
    MainStatement k 4 := by
  obtain ⟨E₇, _, _, _, α, h7, hα⟩ := exists_extension_of_finrank k 7 (by norm_num)
  obtain ⟨E₃, _, _, _, -, h3, -⟩ := exists_extension_of_finrank k 3 (by norm_num)
  obtain ⟨β, hβk, hβ⟩ := exists_good_beta (E₃ := E₃) hq h7 h3 hα
  refine mainStatement_four_of_points h7 h3 hα
    (linearIndependent_pow_of_finrank_prime Nat.prime_three h3 hβk)
    (Fintype.linearIndependent_iff.mpr fun c hc => ?_)
  have hc0 : c = 0 := hβ c
    (by simpa [evalP_apply, Prod.fst_sum] using congrArg Prod.fst hc)
    (by simpa [aeval_cubicPoly, Prod.snd_sum] using congrArg Prod.snd hc)
  simp [hc0]

end MaximalLinearCombinations
