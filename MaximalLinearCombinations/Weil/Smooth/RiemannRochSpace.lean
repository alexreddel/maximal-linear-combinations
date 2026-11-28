module

public import MaximalLinearCombinations.Weil.Smooth.Degree
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Riemann–Roch spaces

Basic properties of `L(D)` and `ℓ(D)` (Stichtenoth, Section 1.4):

* `L(D)` grows with `D`;
* `L(0) = E`, so `ℓ(0) = 1` (an element without poles is a constant);
* `ℓ(A + P) ≤ ℓ(A) + deg P` (`finite_and_ell_add_single_le`);
* consequently every `L(D)` is finite-dimensional, and `ℓ(A + D) ≤ ℓ(A) + deg D` for `D ≥ 0`.
-/

@[expose] public section

namespace MaximalLinearCombinations.Weil

variable {E K : Type*} [Field E] [Field K] [Algebra E K]

open Finsupp

/-! ### Degrees of divisors -/

theorem divisorDeg_zero : divisorDeg (0 : Divisor E K) = 0 := by
  simp [divisorDeg]

theorem divisorDeg_add (A B : Divisor E K) : divisorDeg (A + B) = divisorDeg A + divisorDeg B := by
  rw [divisorDeg, divisorDeg, divisorDeg, Finsupp.sum_add_index']
  · intro P
    simp
  · intro P a b
    ring

theorem divisorDeg_single (P : Place E K) (n : ℤ) :
    divisorDeg (Finsupp.single P n) = n * P.deg := by
  rw [divisorDeg, Finsupp.sum_single_index]
  simp

theorem divisorDeg_neg (A : Divisor E K) : divisorDeg (-A) = -divisorDeg A := by
  have h := divisorDeg_add A (-A)
  rw [add_neg_cancel, divisorDeg_zero] at h
  omega

theorem divisorDeg_sub (A B : Divisor E K) : divisorDeg (A - B) = divisorDeg A - divisorDeg B := by
  rw [sub_eq_add_neg, divisorDeg_add, divisorDeg_neg, sub_eq_add_neg]

/-- The degree of an effective divisor is nonnegative. -/
theorem divisorDeg_nonneg {D : Divisor E K} (hD : 0 ≤ D) : 0 ≤ divisorDeg D := by
  rw [divisorDeg]
  exact Finset.sum_nonneg fun P _ => mul_nonneg (hD P) (Nat.cast_nonneg _)

/-! ### Riemann–Roch spaces -/

theorem mem_riemannRochSpace {D : Divisor E K} {x : K} :
    x ∈ riemannRochSpace D ↔ ∀ P : Place E K, P.v x ≤ WithZero.exp (D P) := by
  simp only [riemannRochSpace, Submodule.mem_iInf]
  rfl

theorem riemannRochSpace_mono {A B : Divisor E K} (h : A ≤ B) :
    riemannRochSpace A ≤ riemannRochSpace B := by
  intro x hx
  rw [mem_riemannRochSpace] at hx ⊢
  exact fun P => (hx P).trans (WithZero.exp_le_exp.mpr (h P))

/-- `L(0) = E`: an element without poles is a constant. -/
theorem riemannRochSpace_zero (hK : IsFunctionField E K) :
    riemannRochSpace (0 : Divisor E K) = LinearMap.range (Algebra.linearMap E K) := by
  ext x
  rw [mem_riemannRochSpace, LinearMap.mem_range]
  constructor
  · intro hx
    by_contra hnot
    have htr : Transcendental E x := hK.transcendental_of_notMem fun ⟨a, ha⟩ => hnot ⟨a, ha⟩
    obtain ⟨P, hP⟩ := exists_place_one_lt hK htr
    exact hP.not_ge (by simpa using hx P)
  · rintro ⟨a, rfl⟩ P
    rw [Finsupp.coe_zero, Pi.zero_apply, WithZero.exp_zero]
    exact P.v_algebraMap_le_one a

theorem finiteDimensional_riemannRochSpace_zero (hK : IsFunctionField E K) :
    FiniteDimensional E (riemannRochSpace (0 : Divisor E K)) := by
  rw [riemannRochSpace_zero hK]
  infer_instance

theorem ell_zero (hK : IsFunctionField E K) : ell (0 : Divisor E K) = 1 := by
  rw [ell, riemannRochSpace_zero hK, LinearMap.finrank_range_of_inj
    (FaithfulSMul.algebraMap_injective E K), Module.finrank_self]

/-- `ℓ(A + P) ≤ ℓ(A) + deg P` (Stichtenoth, Lemma 1.4.8). -/
theorem finite_and_ell_add_single_le (hK : IsFunctionField E K) (A : Divisor E K)
    (P : Place E K) [FiniteDimensional E (riemannRochSpace A)] :
    FiniteDimensional E (riemannRochSpace (A + Finsupp.single P 1)) ∧
      ell (A + Finsupp.single P 1) ≤ ell A + P.deg := by
  classical
  set B := A + Finsupp.single P 1 with hB
  have hBP : B P = A P + 1 := by simp [hB]
  have hBQ : ∀ Q, Q ≠ P → B Q = A Q := fun Q hQ => by
    simp [hB, Ne.symm hQ]
  obtain ⟨t, ht0, ht⟩ := P.exists_ord_eq_one
  set n := B P
  have hPt : P.v (t ^ n) = WithZero.exp (-n) := by
    rw [P.v_eq_exp_ord (zpow_ne_zero _ ht0), P.ord_zpow, ht, mul_one]
  -- multiplication by `t ^ n` maps `L(B)` into the valuation ring of `P`
  have hmul : ∀ z : riemannRochSpace B, t ^ n * (z : K) ∈ P.valuationRing := by
    intro z
    rw [Place.mem_valuationRing, map_mul, hPt]
    have hz := (mem_riemannRochSpace.mp z.2) P
    calc WithZero.exp (-n) * P.v z ≤ WithZero.exp (-n) * WithZero.exp n :=
          mul_le_mul_right hz _
      _ = 1 := by rw [← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero]
  set f : riemannRochSpace B →ₗ[E] P.valuationRing :=
    LinearMap.codRestrict P.valuationRing
      ((LinearMap.mulLeft E (t ^ n)).comp (riemannRochSpace B).subtype) hmul
  set φ : riemannRochSpace B →ₗ[E] P.Residue :=
    (Submodule.mkQ _).comp f with hφ
  -- the kernel of `φ` lies in `L(A)`
  have hker : ∀ z ∈ LinearMap.ker φ, (z : K) ∈ riemannRochSpace A := by
    intro z hz
    rw [LinearMap.mem_ker, hφ, LinearMap.comp_apply, Submodule.mkQ_apply,
      Place.residue_mk_eq_zero] at hz
    have hz' : P.v (t ^ n * (z : K)) < 1 := hz
    rw [mem_riemannRochSpace]
    intro Q
    by_cases hQ : Q = P
    · subst hQ
      rw [map_mul, hPt] at hz'
      have h1 : Q.v (z : K) < WithZero.exp n := by
        have h := mul_lt_mul_of_pos_left hz' (zero_lt_iff.mpr (WithZero.exp_ne_zero (a := n)))
        rwa [← mul_assoc, ← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero, one_mul,
          mul_one] at h
      rw [hBP] at h1
      induction hv : Q.v (z : K) using WithZero.expRecOn with
      | zero => exact zero_le
      | exp k =>
        rw [hv, WithZero.exp_lt_exp] at h1
        rw [WithZero.exp_le_exp]
        omega
    · rw [← hBQ Q hQ]
      exact (mem_riemannRochSpace.mp z.2) Q
  -- an injective map from the kernel to `L(A)`
  set g : LinearMap.ker φ →ₗ[E] riemannRochSpace A :=
    LinearMap.codRestrict (riemannRochSpace A)
      ((riemannRochSpace B).subtype.comp (LinearMap.ker φ).subtype) (fun z => hker z z.2)
  have hginj : Function.Injective g := fun a b hab => by
    have := congrArg Subtype.val hab
    exact Subtype.ext (Subtype.ext this)
  have hres := P.finiteDimensional_residue hK
  have hkerfin : FiniteDimensional E (LinearMap.ker φ) := Module.Finite.of_injective g hginj
  have hBfin : FiniteDimensional E (riemannRochSpace B) := by
    have h := LinearMap.rank_range_add_rank_ker φ
    refine Module.rank_lt_aleph0_iff.mp ?_
    rw [← h]
    exact Cardinal.add_lt_aleph0 (Module.rank_lt_aleph0_iff.mpr inferInstance)
      (Module.rank_lt_aleph0_iff.mpr hkerfin)
  refine ⟨hBfin, ?_⟩
  have h := LinearMap.finrank_range_add_finrank_ker φ
  have h1 : Module.finrank E (LinearMap.range φ) ≤ P.deg := Submodule.finrank_le _
  have h2 : Module.finrank E (LinearMap.ker φ) ≤ ell A :=
    LinearMap.finrank_le_finrank_of_injective hginj
  rw [ell, ← h]
  omega

/-- `ℓ(A + D) ≤ ℓ(A) + deg D` for effective `D`, and `L(A + D)` is finite-dimensional. -/
theorem finite_and_ell_add_le (hK : IsFunctionField E K) (A : Divisor E K)
    [FiniteDimensional E (riemannRochSpace A)] {D : Divisor E K} (hD : 0 ≤ D) :
    FiniteDimensional E (riemannRochSpace (A + D)) ∧
      (ell (A + D) : ℤ) ≤ ell A + divisorDeg D := by
  classical
  -- strong induction on the degree of `D`
  obtain ⟨N, hN⟩ : ∃ N : ℕ, divisorDeg D = N := ⟨(divisorDeg D).toNat,
    (Int.toNat_of_nonneg (divisorDeg_nonneg hD)).symm⟩
  induction N using Nat.strong_induction_on generalizing D with
  | _ N ih =>
    by_cases hD0 : D = 0
    · subst hD0
      rw [add_zero, divisorDeg_zero, add_zero]
      exact ⟨inferInstance, le_rfl⟩
    obtain ⟨P, hP⟩ : ∃ P, D P ≠ 0 := by
      by_contra h
      push Not at h
      exact hD0 (Finsupp.ext h)
    have hPpos : 0 < D P := lt_of_le_of_ne (hD P) (Ne.symm hP)
    set D' := D - Finsupp.single P 1 with hD'
    have hD'nonneg : 0 ≤ D' := fun Q => by
      by_cases hQ : Q = P
      · subst hQ
        simp [hD']
        omega
      · simpa [hD', Ne.symm hQ] using hD Q
    have hdeg : divisorDeg D = divisorDeg D' + P.deg := by
      rw [hD', divisorDeg_sub, divisorDeg_single]
      ring
    have hPdeg := P.deg_pos hK
    have hD'deg := divisorDeg_nonneg hD'nonneg
    have hN' : divisorDeg D' = (N - P.deg : ℕ) := by
      have : P.deg ≤ N := by omega
      push_cast [this]
      omega
    obtain ⟨hfin', hle'⟩ := ih (N - P.deg) (by omega) hD'nonneg hN'
    have hstep := finite_and_ell_add_single_le hK (A + D') P
    have hAD : A + D' + Finsupp.single P 1 = A + D := by
      rw [hD', add_assoc, sub_add_cancel]
    rw [hAD] at hstep
    refine ⟨hstep.1, ?_⟩
    have := hstep.2
    rw [hdeg]
    omega

/-- Every Riemann–Roch space is finite-dimensional. -/
theorem finiteDimensional_riemannRochSpace (hK : IsFunctionField E K) (D : Divisor E K) :
    FiniteDimensional E (riemannRochSpace D) := by
  classical
  have := finiteDimensional_riemannRochSpace_zero hK
  set Dp : Divisor E K := D.mapRange (fun n => max n 0) (by simp) with hDp
  have hle : D ≤ Dp := fun P => by simp [hDp]
  have hnn : 0 ≤ Dp := fun P => by simp [hDp]
  have h := (finite_and_ell_add_le hK 0 hnn).1
  rw [zero_add] at h
  exact Submodule.finiteDimensional_of_le (riemannRochSpace_mono hle)

/-- `ℓ(D) ≤ deg D + 1` for effective `D`. -/
theorem ell_le_of_nonneg (hK : IsFunctionField E K) {D : Divisor E K} (hD : 0 ≤ D) :
    (ell D : ℤ) ≤ divisorDeg D + 1 := by
  have := finiteDimensional_riemannRochSpace_zero hK
  have h := (finite_and_ell_add_le hK 0 hD).2
  rw [zero_add, ell_zero hK] at h
  push_cast at h
  omega

end MaximalLinearCombinations.Weil
