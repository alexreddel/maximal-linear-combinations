module

public import MaximalLinearCombinations.Weil.Smooth.ZeroBound
public import MaximalLinearCombinations.Weil.Smooth.RiemannRochSpace

/-!
# The degree of the pole divisor

For `x ∈ K` transcendental over `E`, the pole divisor `(x)_∞ = ∑_{P pole} (-ord_P x) P` has
degree `[K : E(x)]`; so does the zero divisor `(x)_0 = (x⁻¹)_∞`.  Consequently the principal
divisor `(x) = (x)_0 - (x)_∞` has degree zero (Stichtenoth, Theorem 1.4.11).

The inequality `deg (x)_∞ ≤ [K : E(x)]` is `sum_ord_mul_deg_le` applied to `x⁻¹`.  For the other
inequality, if `u₁, …, u_n` is a basis of `K/E(x)` and `C` bounds their poles, the `(l + 1) n`
elements `x ^ k u_i` (`k ≤ l`) are linearly independent over `E` and lie in `L(l (x)_∞ + C)`,
whose dimension is at most `l deg (x)_∞ + deg C + 1`.
-/

@[expose] public section

open Polynomial IntermediateField

namespace MaximalLinearCombinations.Weil

variable {E K : Type*} [Field E] [Field K] [Algebra E K]

/-- An element has finitely many zeros. -/
theorem finite_zeros (hK : IsFunctionField E K) {x : K} (hx0 : x ≠ 0) :
    {P : Place E K | P.v x < 1}.Finite := by
  by_cases hconst : x ∈ Set.range (algebraMap E K)
  · obtain ⟨a, rfl⟩ := hconst
    have ha : a ≠ 0 := fun h => hx0 (by rw [h, map_zero])
    refine Set.finite_empty.subset fun P hP => ?_
    simp [Set.mem_ofPred_eq, P.trivial_on a ha] at hP
  have htr := hK.transcendental_of_notMem hconst
  have := hK.finiteDimensional htr
  by_contra hinf
  obtain ⟨t, ht, htcard⟩ :=
    (Set.not_finite.mp hinf).exists_subset_card_eq (Module.finrank E⟮x⟯ K + 1)
  have h := sum_ord_mul_deg_le hK hx0 t fun P hP => ht hP
  have hge : (t.card : ℤ) ≤ ∑ P ∈ t, P.ord x * P.deg := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_le_sum fun P hP => ?_
    have h1 := (P.v_lt_one_iff hx0).mp (ht hP)
    have h2 := P.deg_pos hK
    push_cast
    nlinarith
  rw [htcard] at hge
  push_cast at hge
  omega

/-- An element has finitely many poles. -/
theorem finite_poles (hK : IsFunctionField E K) (x : K) :
    {P : Place E K | 1 < P.v x}.Finite := by
  by_cases hx0 : x = 0
  · refine Set.finite_empty.subset fun P hP => ?_
    simp [hx0] at hP
  refine (finite_zeros hK (inv_ne_zero hx0)).subset fun P hP => ?_
  simp only [Set.mem_ofPred_eq, map_inv₀] at hP ⊢
  exact inv_lt_one_of_one_lt₀ hP

open Classical in
/-- The pole divisor `(x)_∞ = ∑_{P pole of x} (-ord_P x) P`. -/
noncomputable def poleDivisor (x : K) : Divisor E K :=
  if h : {P : Place E K | 1 < P.v x}.Finite then
    Finsupp.onFinset h.toFinset (fun P => if 1 < P.v x then -P.ord x else 0) (by
      intro P hP
      by_contra hn
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hn
      simp [hn] at hP)
  else 0

theorem poleDivisor_apply (hK : IsFunctionField E K) (x : K) (P : Place E K) :
    poleDivisor x P = if 1 < P.v x then -P.ord x else 0 := by
  rw [poleDivisor]
  simp only [finite_poles hK x, ↓reduceDIte, Finsupp.onFinset_apply]

theorem poleDivisor_nonneg (hK : IsFunctionField E K) (x : K) : 0 ≤ poleDivisor (E := E) x := by
  intro P
  rw [poleDivisor_apply hK, Finsupp.coe_zero, Pi.zero_apply]
  split_ifs with h
  · have hx0 : x ≠ 0 := by
      rintro rfl
      simp at h
    have := (P.v_le_one_iff hx0).not.mp (not_le.mpr h)
    omega
  · exact le_rfl

/-- `P.v x ≤ exp ((x)_∞ (P))`. -/
theorem v_le_exp_poleDivisor (hK : IsFunctionField E K) (x : K) (P : Place E K) :
    P.v x ≤ WithZero.exp (poleDivisor x P) := by
  rw [poleDivisor_apply hK]
  split_ifs with h
  · have hx0 : x ≠ 0 := by
      rintro rfl
      simp at h
    rw [P.v_eq_exp_ord hx0]
  · rw [WithZero.exp_zero]
    exact not_lt.mp h

theorem one_le_exp_poleDivisor (hK : IsFunctionField E K) (x : K) (P : Place E K) :
    1 ≤ WithZero.exp (poleDivisor (E := E) x P) := by
  rw [← WithZero.exp_zero, WithZero.exp_le_exp]
  exact poleDivisor_nonneg hK x P

theorem divisorDeg_nsmul (n : ℕ) (D : Divisor E K) : divisorDeg (n • D) = n * divisorDeg D := by
  induction n with
  | zero => simp [divisorDeg_zero]
  | succ n ih =>
    rw [succ_nsmul, divisorDeg_add, ih]
    push_cast
    ring

/-- The degree of the pole divisor, as a sum over the poles. -/
theorem divisorDeg_poleDivisor (hK : IsFunctionField E K) (x : K) :
    divisorDeg (poleDivisor (E := E) x) =
      ∑ P ∈ (finite_poles hK x).toFinset, -P.ord x * P.deg := by
  rw [divisorDeg, Finsupp.sum_of_support_subset _ (s := (finite_poles hK x).toFinset)]
  · refine Finset.sum_congr rfl fun P hP => ?_
    have h : 1 < P.v x := (finite_poles hK x).mem_toFinset.mp hP
    rw [poleDivisor_apply hK]
    simp only [h, ↓reduceIte]
  · intro P hP
    rw [Finsupp.mem_support_iff, poleDivisor_apply hK] at hP
    rw [Set.Finite.mem_toFinset]
    by_contra h
    exact hP (by simp only [Set.mem_ofPred_eq] at h; simp only [h, ↓reduceIte])
  · intro P _
    simp

theorem adjoin_inv_eq (x : K) : E⟮x⁻¹⟯ = E⟮x⟯ := by
  apply le_antisymm
  · rw [adjoin_simple_le_iff]
    exact inv_mem (mem_adjoin_simple_self E x)
  · rw [adjoin_simple_le_iff]
    simpa using inv_mem (mem_adjoin_simple_self E x⁻¹)

theorem finrank_adjoin_inv (x : K) :
    Module.finrank E⟮x⁻¹⟯ K = Module.finrank E⟮x⟯ K := by
  rw [adjoin_inv_eq]

/-- `deg (x)_∞ ≤ [K : E(x)]`. -/
theorem divisorDeg_poleDivisor_le (hK : IsFunctionField E K) {x : K} (hx : Transcendental E x) :
    divisorDeg (poleDivisor (E := E) x) ≤ Module.finrank E⟮x⟯ K := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hx isAlgebraic_zero
  have hinv : Transcendental E x⁻¹ := fun h => hx (by simpa using h.inv)
  have := hK.finiteDimensional hinv
  have h := sum_ord_mul_deg_le hK (inv_ne_zero hx0) (finite_poles hK x).toFinset
    (fun P hP => by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hP
      rw [map_inv₀]
      exact inv_lt_one_of_one_lt₀ hP)
  rw [divisorDeg_poleDivisor hK, ← finrank_adjoin_inv]
  convert h using 2 with P
  rw [Place.ord_inv]

/-- For a basis `u` of `K/E(x)` with `x` transcendental, the elements `x ^ k * u i` with
`k ≤ l` are linearly independent over `E`. -/
private theorem linearIndependent_pow_mul_basis {x : K} (hx : Transcendental E x) {n : ℕ}
    (u : Module.Basis (Fin n) E⟮x⟯ K) (l : ℕ) :
    LinearIndependent E fun ki : Fin (l + 1) × Fin n => x ^ (ki.1 : ℕ) * u ki.2 := by
  rw [Fintype.linearIndependent_iff]
  intro g hg ki
  -- regroup as a combination of the basis with coefficients `p i (x)` in `E(x)`
  have hpmem (q : E[X]) : aeval x q ∈ E⟮x⟯ :=
    IntermediateField.algebra_adjoin_le_adjoin E {x} (Polynomial.aeval_mem_adjoin_singleton E x)
  let p : Fin n → E[X] := fun i => ∑ k : Fin (l + 1), monomial (k : ℕ) (g (k, i))
  have hsum : ∑ i, (⟨aeval x (p i), hpmem _⟩ : E⟮x⟯) • u i = 0 := by
    rw [← hg, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [IntermediateField.smul_def]
    change aeval x (p i) * u i = _
    simp only [p, map_sum]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [aeval_monomial, Algebra.smul_def]
    ring
  -- the coefficient `p i (x)` vanishes, hence so does `p i` since `x` is transcendental
  have hp0 : aeval x (p ki.2) = 0 :=
    congrArg Subtype.val ((Fintype.linearIndependent_iff.mp u.linearIndependent) _ hsum ki.2)
  have hpz : p ki.2 = 0 := by
    by_contra h
    exact hx ⟨_, h, hp0⟩
  have := congrArg (fun q : E[X] => q.coeff (ki.1 : ℕ)) hpz
  simp only [p, finsetSum_coeff, coeff_monomial, coeff_zero] at this
  rw [Finset.sum_eq_single ki.1] at this
  · simpa using this
  · intro k _ hk
    exact Finsupp.single_eq_of_ne (fun h => hk (Fin.ext (by omega)))
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- If `C` bounds the poles of `u`, then `x ^ k * u ∈ L(l (x)_∞ + C)` for `k ≤ l`. -/
private theorem pow_mul_mem_riemannRochSpace (hK : IsFunctionField E K) (x u : K)
    {C : Divisor E K} (hC : ∀ P, poleDivisor u P ≤ C P) {k l : ℕ} (hkl : k ≤ l) :
    x ^ k * u ∈ riemannRochSpace (l • poleDivisor x + C) := by
  rw [mem_riemannRochSpace]
  intro P
  simp only [map_mul, map_pow, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
    nsmul_eq_mul, WithZero.exp_add]
  refine mul_le_mul' ?_ ?_
  · calc P.v x ^ k ≤ WithZero.exp (poleDivisor x P) ^ k :=
          pow_le_pow_left₀ zero_le (v_le_exp_poleDivisor hK x P) _
      _ ≤ WithZero.exp (poleDivisor x P) ^ l :=
          pow_le_pow_right₀ (one_le_exp_poleDivisor hK x P) hkl
      _ = WithZero.exp ((l : ℤ) * poleDivisor x P) := by
          rw [← WithZero.exp_nsmul, nsmul_eq_mul]
  · exact (v_le_exp_poleDivisor hK u P).trans (WithZero.exp_le_exp.mpr (hC P))

/-- `deg (x)_∞ ≥ [K : E(x)]`. -/
theorem le_divisorDeg_poleDivisor (hK : IsFunctionField E K) {x : K} (hx : Transcendental E x) :
    (Module.finrank E⟮x⟯ K : ℤ) ≤ divisorDeg (poleDivisor (E := E) x) := by
  have := hK.finiteDimensional hx
  set n := Module.finrank E⟮x⟯ K
  let u := Module.finBasis E⟮x⟯ K
  set B : Divisor E K := poleDivisor x
  set C : Divisor E K := ∑ i, poleDivisor (u i) with hC
  have hBnn : 0 ≤ B := poleDivisor_nonneg hK x
  have hCnn : 0 ≤ C := Finset.sum_nonneg fun i _ => poleDivisor_nonneg hK (u i)
  have hCi : ∀ i P, poleDivisor (E := E) (u i) P ≤ C P := by
    intro i P
    rw [hC, Finsupp.finsetSum_apply]
    exact Finset.single_le_sum (f := fun j => poleDivisor (E := E) (u j) P)
      (fun j _ => poleDivisor_nonneg hK (u j) P) (Finset.mem_univ i)
  -- `L(l B + C)` contains the `(l + 1) n` independent elements `x ^ k u i` (`k ≤ l`)
  have key : ∀ l : ℕ, ((l + 1) * n : ℤ) ≤ l * divisorDeg B + divisorDeg C + 1 := by
    intro l
    set D : Divisor E K := l • B + C with hD
    have := finiteDimensional_riemannRochSpace hK D
    let f : Fin (l + 1) × Fin n → riemannRochSpace D := fun ki =>
      ⟨_, pow_mul_mem_riemannRochSpace hK x (u ki.2) (hCi ki.2) (Nat.lt_succ_iff.mp ki.1.2)⟩
    have hli : LinearIndependent E f :=
      .of_comp (riemannRochSpace D).subtype (linearIndependent_pow_mul_basis hx u l)
    have hcard := hli.fintype_card_le_finrank
    simp only [Fintype.card_prod, Fintype.card_fin] at hcard
    have hell := ell_le_of_nonneg hK (add_nonneg (nsmul_nonneg hBnn l) hCnn)
    rw [divisorDeg_add, divisorDeg_nsmul] at hell
    have : ((l + 1) * n : ℤ) ≤ ell D := by exact_mod_cast hcard
    linarith
  -- if `deg B < n`, then `l = deg C + 1` contradicts `key l`
  by_contra! hlt
  obtain ⟨l, hl⟩ : ∃ l : ℕ, (l : ℤ) = divisorDeg C + 1 :=
    ⟨(divisorDeg C + 1).toNat, Int.toNat_of_nonneg (by linarith [divisorDeg_nonneg hCnn])⟩
  have h1 : (l : ℤ) * divisorDeg B ≤ l * (n - 1) :=
    mul_le_mul_of_nonneg_left (by omega) (by omega)
  nlinarith [key l, divisorDeg_nonneg hBnn]

/-- **Stichtenoth, Theorem 1.4.11.** `deg (x)_∞ = [K : E(x)]`. -/
theorem divisorDeg_poleDivisor_eq (hK : IsFunctionField E K) {x : K} (hx : Transcendental E x) :
    divisorDeg (poleDivisor (E := E) x) = Module.finrank E⟮x⟯ K :=
  le_antisymm (divisorDeg_poleDivisor_le hK hx) (le_divisorDeg_poleDivisor hK hx)

/-- The zero divisor `(x)_0 = (x⁻¹)_∞`. -/
noncomputable def zeroDivisor (x : K) : Divisor E K := poleDivisor x⁻¹

/-- `deg (x)_0 = [K : E(x)]`. -/
theorem divisorDeg_zeroDivisor_eq (hK : IsFunctionField E K) {x : K} (hx : Transcendental E x) :
    divisorDeg (zeroDivisor (E := E) x) = Module.finrank E⟮x⟯ K := by
  have hinv : Transcendental E x⁻¹ := fun h => hx (by simpa using h.inv)
  rw [zeroDivisor, divisorDeg_poleDivisor_eq hK hinv, finrank_adjoin_inv]

/-- The principal divisor `(x) = (x)_0 - (x)_∞`. -/
noncomputable def principalDivisor (x : K) : Divisor E K := zeroDivisor x - poleDivisor x

/-- **A principal divisor has degree zero.** -/
theorem divisorDeg_principalDivisor (hK : IsFunctionField E K) {x : K} (hx0 : x ≠ 0) :
    divisorDeg (principalDivisor (E := E) x) = 0 := by
  rw [principalDivisor, divisorDeg_sub]
  by_cases hconst : x ∈ Set.range (algebraMap E K)
  · obtain ⟨a, rfl⟩ := hconst
    have ha : a ≠ 0 := fun h => hx0 (by rw [h, map_zero])
    have h0 : ∀ y : K, (∀ P : Place E K, ¬ 1 < P.v y) → poleDivisor (E := E) y = 0 := by
      intro y hy
      ext P
      rw [poleDivisor_apply hK, Finsupp.coe_zero, Pi.zero_apply]
      simp only [hy P, ↓reduceIte]
    rw [zeroDivisor, h0 _ (fun P => by simp [P.trivial_on a ha]),
      h0 _ (fun P => by simp [P.trivial_on a ha]), divisorDeg_zero, sub_zero]
  · have htr := hK.transcendental_of_notMem hconst
    rw [divisorDeg_zeroDivisor_eq hK htr, divisorDeg_poleDivisor_eq hK htr, sub_self]

/-- The coefficient of a principal divisor is the order at the place. -/
theorem principalDivisor_apply (hK : IsFunctionField E K) {x : K} (hx : x ≠ 0)
    (P : Place E K) : principalDivisor x P = P.ord x := by
  have hlt {t : K} (ht : t ≠ 0) : 1 < P.v t ↔ P.ord t < 0 := by
    rw [← not_le, P.v_le_one_iff ht, not_le]
  rw [principalDivisor, Finsupp.sub_apply, zeroDivisor, poleDivisor_apply hK,
    poleDivisor_apply hK]
  simp only [hlt (inv_ne_zero hx), hlt hx, P.ord_inv]
  split_ifs <;> omega

/-- A nonzero function is a section of `D` exactly when adding its divisor makes `D` effective. -/
theorem mem_riemannRochSpace_iff_effective (hK : IsFunctionField E K)
    {D : Divisor E K} {x : K} (hx : x ≠ 0) :
    x ∈ riemannRochSpace D ↔ 0 ≤ D + principalDivisor x := by
  rw [mem_riemannRochSpace, Finsupp.le_def]
  refine forall_congr' fun P => ?_
  rw [Finsupp.add_apply, Finsupp.zero_apply, principalDivisor_apply hK hx, P.v_eq_exp_ord hx,
    WithZero.exp_le_exp]
  omega

end MaximalLinearCombinations.Weil
