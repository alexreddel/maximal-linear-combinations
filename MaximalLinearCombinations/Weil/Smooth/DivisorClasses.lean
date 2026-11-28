module

public import MaximalLinearCombinations.Weil.Smooth.LinearSystem
public import MaximalLinearCombinations.Weil.Smooth.DivisorClass
public import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# Divisor classes and the number of effective divisors of a given degree

Two divisors are linearly equivalent if they differ by a principal divisor.  We define the
divisor class group `DivisorClass E K = Div ⧸ Princ` and prove, over a finite field `E` with `q`
elements:

* there are finitely many effective divisors of each degree (`finite_effectiveOfDeg`);
* if Riemann's inequality holds with some `γ`, there are finitely many classes of each degree
  (`finite_classesOfDeg`); every class of degree `≥ γ` contains an effective divisor;
* if moreover a divisor of degree one exists, the number of classes of degree `n` is the same
  number `h` for every `n` (`ncard_classesOfDeg`);
* grouping effective divisors by class (compare Stichtenoth, Section 5.1): if
  `ℓ(D) = deg D + 1 - g` for every `D` with `deg D ≥ 2g - 1`, then for `n ≥ 2g - 1`
  the number `A_n` of effective divisors of degree `n` satisfies
  `(q - 1) A_n = h (q ^ (n + 1 - g) - 1)` (`effectiveCount_formula`).
-/

@[expose] public section

namespace MaximalLinearCombinations.Weil

variable {E K : Type*} [Field E] [Field K] [Algebra E K]

/-! ### Principal divisors form a subgroup -/

variable (E K) in
/-- The subgroup of principal divisors. -/
noncomputable def principalDivisors : AddSubgroup (Divisor E K) :=
  AddSubgroup.closure (Set.range fun x : Kˣ => principalDivisor (E := E) (x : K))

theorem mem_principalDivisors (hK : IsFunctionField E K) {D : Divisor E K} :
    D ∈ principalDivisors E K ↔ ∃ x : K, x ≠ 0 ∧ D = principalDivisor x := by
  constructor
  · intro h
    induction h using AddSubgroup.closure_induction with
    | mem D hD =>
      obtain ⟨u, rfl⟩ := hD
      exact ⟨u, u.ne_zero, rfl⟩
    | zero => exact ⟨1, one_ne_zero, (principalDivisor_one hK).symm⟩
    | add D D' _ _ h h' =>
      obtain ⟨x, hx, rfl⟩ := h
      obtain ⟨y, hy, rfl⟩ := h'
      exact ⟨x * y, mul_ne_zero hx hy, (principalDivisor_mul hK hx hy).symm⟩
    | neg D _ h =>
      obtain ⟨x, hx, rfl⟩ := h
      exact ⟨x⁻¹, inv_ne_zero hx, (principalDivisor_inv hK hx).symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact AddSubgroup.subset_closure ⟨Units.mk0 x hx, rfl⟩

variable (E K) in
/-- The divisor class group `Div(K) / Princ(K)`. -/
abbrev DivisorClass := Divisor E K ⧸ principalDivisors E K

theorem divisorClass_eq_iff (hK : IsFunctionField E K) {D D' : Divisor E K} :
    (D : DivisorClass E K) = D' ↔ ∃ x : K, x ≠ 0 ∧ D' = D + principalDivisor x := by
  rw [QuotientAddGroup.eq, mem_principalDivisors hK]
  exact exists_congr fun x => and_congr_right fun _ => neg_add_eq_iff_eq_add

/-- Linearly equivalent divisors have the same degree. -/
theorem divisorDeg_eq_of_divisorClass_eq (hK : IsFunctionField E K) {D D' : Divisor E K}
    (h : (D : DivisorClass E K) = D') : divisorDeg D = divisorDeg D' := by
  obtain ⟨x, hx, rfl⟩ := (divisorClass_eq_iff hK).mp h
  rw [divisorDeg_add, divisorDeg_principalDivisor hK hx, add_zero]

/-- The complete linear system of `D` is the set of effective divisors in the class of `D`. -/
theorem linearSystem_eq (hK : IsFunctionField E K) (D : Divisor E K) :
    linearSystem D =
      {B : Divisor E K | 0 ≤ B ∧ (B : DivisorClass E K) = (D : DivisorClass E K)} := by
  ext B
  refine and_congr_right fun _ => ?_
  rw [eq_comm, divisorClass_eq_iff hK]

/-! ### Effective divisors of a given degree -/

/-- The effective divisors of degree `n`. -/
def effectiveOfDeg (n : ℤ) : Set (Divisor E K) :=
  {D | 0 ≤ D ∧ divisorDeg D = n}

/-- For an effective divisor, each term `D(P) deg P` is at most the degree. -/
theorem coeff_mul_deg_le_divisorDeg {D : Divisor E K} (hD : 0 ≤ D) (P : Place E K) :
    D P * P.deg ≤ divisorDeg D := by
  classical
  by_cases hP : P ∈ D.support
  · rw [divisorDeg, Finsupp.sum]
    exact Finset.single_le_sum (f := fun Q => D Q * (Q.deg : ℤ))
      (fun Q _ => mul_nonneg (hD Q) (Nat.cast_nonneg _)) hP
  · rw [Finsupp.notMem_support_iff.mp hP, zero_mul]
    exact divisorDeg_nonneg hD

/-- **Stichtenoth, Lemma 5.1.1.** There are finitely many effective divisors of each degree. -/
theorem finite_effectiveOfDeg [Finite E] (hK : IsFunctionField E K) (n : ℤ) :
    (effectiveOfDeg (E := E) (K := K) n).Finite := by
  classical
  set S := (finite_places_deg_le hK n.toNat).toFinset with hS
  let g : (S → Fin (n.toNat + 1)) → Divisor E K := fun f =>
    Finsupp.onFinset S (fun P => if h : P ∈ S then ((f ⟨P, h⟩ : ℕ) : ℤ) else 0) (by
      intro P hP
      by_contra h
      simp [h] at hP)
  refine (Set.finite_range g).subset ?_
  rintro D ⟨hD0, hDn⟩
  have hbound (P : Place E K) (hP : D P ≠ 0) : P.deg ≤ n.toNat ∧ D P ≤ n := by
    have h1 := coeff_mul_deg_le_divisorDeg hD0 P
    have h2 : (1 : ℤ) ≤ P.deg := by exact_mod_cast P.deg_pos hK
    have h3 : 1 ≤ D P := by have h0 : (0 : ℤ) ≤ D P := hD0 P; omega
    rw [hDn] at h1
    constructor
    · have : (P.deg : ℤ) ≤ n := by nlinarith
      omega
    · nlinarith
  refine ⟨fun P => ⟨(D P).toNat, ?_⟩, ?_⟩
  · by_cases hP : D (P : Place E K) = 0
    · simp [hP]
    · have := (hbound P hP).2
      omega
  · ext P
    simp only [g, Finsupp.onFinset_apply]
    split_ifs with h
    · have h0 : (0 : ℤ) ≤ D P := hD0 P
      omega
    · by_contra hne
      refine h ?_
      rw [hS, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      exact (hbound P (Ne.symm hne)).1

/-! ### Classes of a given degree -/

/-- The divisor classes of degree `n`. -/
noncomputable def classesOfDeg (n : ℤ) : Set (DivisorClass E K) :=
  (fun D : Divisor E K => (D : DivisorClass E K)) '' {D | divisorDeg D = n}

theorem mem_classesOfDeg (hK : IsFunctionField E K) {n : ℤ} {D : Divisor E K} :
    (D : DivisorClass E K) ∈ classesOfDeg n ↔ divisorDeg D = n := by
  constructor
  · rintro ⟨D', hD', h⟩
    rw [← divisorDeg_eq_of_divisorClass_eq hK h]
    exact hD'
  · exact fun h => ⟨D, h, rfl⟩

/-- A divisor with `ℓ(D) ≥ 1` is linearly equivalent to an effective divisor. -/
theorem exists_effective_of_one_le_ell (hK : IsFunctionField E K) {D : Divisor E K}
    (hD : 1 ≤ ell D) : ∃ B : Divisor E K, 0 ≤ B ∧ (B : DivisorClass E K) = D := by
  have hne : riemannRochSpace D ≠ ⊥ := by
    intro h
    rw [ell, h, finrank_bot] at hD
    omega
  obtain ⟨x, hxL, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine ⟨D + principalDivisor x, (mem_riemannRochSpace_iff_effective hK hx0).mp hxL, ?_⟩
  exact ((divisorClass_eq_iff hK).mpr ⟨x, hx0, rfl⟩).symm

/-- If Riemann's inequality holds with `γ`, each class of degree `n ≥ γ` contains an effective
divisor. -/
theorem classesOfDeg_subset (hK : IsFunctionField E K) {γ : ℕ} (hγ : RiemannBound E K γ)
    {n : ℤ} (hn : (γ : ℤ) ≤ n) :
    classesOfDeg n ⊆ (fun D : Divisor E K => (D : DivisorClass E K)) '' effectiveOfDeg n := by
  rintro _ ⟨D, hD, rfl⟩
  have h1 : 1 ≤ ell D := by
    have := hγ D
    rw [Set.mem_ofPred_eq.mp hD] at this
    omega
  obtain ⟨B, hB0, hB⟩ := exists_effective_of_one_le_ell hK h1
  refine ⟨B, ⟨hB0, ?_⟩, hB⟩
  rw [divisorDeg_eq_of_divisorClass_eq hK hB]
  exact hD

/-- Translating classes by a fixed divisor. -/
theorem classesOfDeg_add (T : Divisor E K) (n : ℤ) :
    classesOfDeg (n + divisorDeg T) =
      (fun c : DivisorClass E K => c + (T : DivisorClass E K)) '' classesOfDeg n := by
  ext c
  constructor
  · rintro ⟨D, hD, rfl⟩
    refine ⟨((D - T : Divisor E K) : DivisorClass E K), ⟨D - T, ?_, rfl⟩, ?_⟩
    · rw [Set.mem_ofPred_eq, divisorDeg_sub, Set.mem_ofPred_eq.mp hD]
      ring
    · simp only
      rw [← QuotientAddGroup.mk_add, sub_add_cancel]
  · rintro ⟨_, ⟨D, hD, rfl⟩, rfl⟩
    refine ⟨D + T, ?_, rfl⟩
    rw [Set.mem_ofPred_eq, divisorDeg_add, Set.mem_ofPred_eq.mp hD]

/-- **Stichtenoth, Proposition 5.1.3.** If Riemann's inequality holds with some `γ`, there are
finitely many divisor classes of each degree; in particular the class number is finite. -/
theorem finite_classesOfDeg [Finite E] (hK : IsFunctionField E K) {γ : ℕ}
    (hγ : RiemannBound E K γ) (n : ℤ) : (classesOfDeg (E := E) (K := K) n).Finite := by
  obtain ⟨P⟩ := nonempty_place hK
  set T : Divisor E K := (γ - n).toNat • Finsupp.single P 1 with hT
  have hTdeg : divisorDeg T = (γ - n).toNat * P.deg := by
    rw [hT, divisorDeg_nsmul, divisorDeg_single, one_mul]
  have hfin : (classesOfDeg (E := E) (K := K) (n + divisorDeg T)).Finite := by
    refine ((finite_effectiveOfDeg hK _).image _).subset (classesOfDeg_subset hK hγ ?_)
    have h2 : (1 : ℤ) ≤ P.deg := by exact_mod_cast P.deg_pos hK
    rw [hTdeg]
    have h3 : (0 : ℤ) ≤ (γ - n).toNat := by positivity
    have h4 : (γ : ℤ) - n ≤ (γ - n).toNat := Int.self_le_toNat _
    nlinarith
  rw [classesOfDeg_add] at hfin
  exact Set.Finite.of_finite_image hfin (add_left_injective _).injOn

theorem divisorDeg_zsmul (n : ℤ) (D : Divisor E K) : divisorDeg (n • D) = n * divisorDeg D := by
  induction n using Int.induction_on with
  | zero => simp [divisorDeg_zero]
  | succ n ih => rw [add_zsmul, one_zsmul, divisorDeg_add, ih]; ring
  | pred n ih => rw [sub_zsmul, one_zsmul, sub_eq_add_neg, divisorDeg_add, divisorDeg_neg, ih]; ring

/-- With a divisor of degree one, all degrees have the same number of classes. -/
theorem ncard_classesOfDeg {D₁ : Divisor E K}
    (hD₁ : divisorDeg D₁ = 1) (n : ℤ) :
    (classesOfDeg (E := E) (K := K) n).ncard = (classesOfDeg (E := E) (K := K) 0).ncard := by
  have h := classesOfDeg_add (n • D₁) 0
  rw [divisorDeg_zsmul, hD₁, zero_add, mul_one] at h
  rw [h, Set.ncard_image_of_injective _ (add_left_injective _)]

/-! ### Counting effective divisors by class -/

/-- The effective divisors of degree `deg D` in the class of `D` form its linear system. -/
private theorem linearSystem_eq_effectiveOfDeg_inter (hK : IsFunctionField E K) {D : Divisor E K}
    {n : ℤ} (hD : divisorDeg D = n) :
    linearSystem D = {B | B ∈ effectiveOfDeg n ∧ (B : DivisorClass E K) = D} := by
  rw [linearSystem_eq hK]
  ext B
  simp only [effectiveOfDeg, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hB0, hB⟩
    exact ⟨⟨hB0, (divisorDeg_eq_of_divisorClass_eq hK hB).trans hD⟩, hB⟩
  · rintro ⟨⟨hB0, _⟩, hB⟩
    exact ⟨hB0, hB⟩

private theorem sub_one_mul_div_sub_one (q m : ℕ) (hq : 1 < q) :
    ((q : ℤ) - 1) * (((q ^ m - 1) / (q - 1) : ℕ) : ℤ) = (q : ℤ) ^ m - 1 := by
  obtain ⟨k, hk⟩ : q - 1 ∣ q ^ m - 1 := by simpa using Nat.sub_dvd_pow_sub_pow q 1 m
  rw [hk, Nat.mul_div_cancel_left k (by omega)]
  have h := congrArg (Nat.cast : ℕ → ℤ) hk
  push_cast [Nat.cast_sub (Nat.one_le_pow m q (by omega)), Nat.cast_sub hq.le] at h
  linarith

/-- **Counting effective divisors by class** (compare Stichtenoth, Section 5.1). Over a field
with `q` elements, suppose Riemann's inequality holds with some `γ`, there is a divisor of degree
one, and `ℓ(D) = deg D + 1 - g` whenever `deg D ≥ 2g - 1`. Then for `n ≥ 2g - 1` the number `A_n`
of effective divisors of degree `n` satisfies `(q - 1) A_n = h (q ^ (n + 1 - g) - 1)`, where `h`
is the number of divisor classes of degree zero. -/
theorem effectiveCount_formula [Finite E] (hK : IsFunctionField E K) {γ : ℕ}
    (hγ : RiemannBound E K γ) {D₁ : Divisor E K} (hD₁ : divisorDeg D₁ = 1) (g : ℕ)
    (hell : ∀ D : Divisor E K, 2 * (g : ℤ) - 1 ≤ divisorDeg D → (ell D : ℤ) = divisorDeg D + 1 - g)
    (n : ℕ) (hn : 2 * g ≤ n + 1) :
    ((Nat.card E : ℤ) - 1) * (effectiveOfDeg (E := E) (K := K) n).ncard =
      (classesOfDeg (E := E) (K := K) 0).ncard * ((Nat.card E : ℤ) ^ (n + 1 - g) - 1) := by
  classical
  set q := Nat.card E
  set eff := (finite_effectiveOfDeg (E := E) (K := K) hK n).toFinset with heff
  set cls := (finite_classesOfDeg (E := E) (K := K) hK hγ n).toFinset with hcls
  -- each fibre of `eff → cls` is a complete linear system with `(q ^ (n + 1 - g) - 1) / (q - 1)`
  -- elements
  have hfib : ∀ c ∈ cls, (eff.filter fun D : Divisor E K => (D : DivisorClass E K) = c).card =
      (q ^ (n + 1 - g) - 1) / (q - 1) := by
    intro c hc
    rw [hcls, Set.Finite.mem_toFinset] at hc
    obtain ⟨D, hD, rfl⟩ := hc
    have hD : divisorDeg D = n := hD
    have hl : ell D = n + 1 - g := by
      have := hell D (by omega)
      omega
    rw [← Set.ncard_coe_finset, Finset.coe_filter, heff]
    simp only [Set.Finite.mem_toFinset]
    rw [← linearSystem_eq_effectiveOfDeg_inter hK hD, ncard_linearSystem hK D, hl]
  have hcard : eff.card = cls.card * ((q ^ (n + 1 - g) - 1) / (q - 1)) := by
    rw [Finset.card_eq_sum_card_fiberwise (t := cls)
      (f := fun D : Divisor E K => (D : DivisorClass E K))]
    · rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
    · intro D hD
      simp only [Finset.mem_coe, heff, hcls, Set.Finite.mem_toFinset] at hD ⊢
      rw [mem_classesOfDeg hK]
      exact hD.2
  have hA : (effectiveOfDeg (E := E) (K := K) n).ncard = eff.card :=
    Set.ncard_eq_toFinset_card _ _
  have hh : (classesOfDeg (E := E) (K := K) 0).ncard = cls.card := by
    rw [← ncard_classesOfDeg hD₁ n, Set.ncard_eq_toFinset_card _ (finite_classesOfDeg hK hγ _)]
  rw [hA, hh, hcard, Nat.cast_mul, mul_left_comm, sub_one_mul_div_sub_one q _ Finite.one_lt_card]

end MaximalLinearCombinations.Weil
