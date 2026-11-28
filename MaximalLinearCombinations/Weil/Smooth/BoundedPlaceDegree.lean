module

public import MaximalLinearCombinations.Weil.Smooth.PoleDivisor
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.FieldTheory.Finite.Basic

/-!
# Places of bounded degree

For a place `P` over a finite constant field of size `q`, a function regular at `P`
satisfies the Frobenius congruence with exponent `q^n` whenever the place degree divides `n`.
A transcendental function and the zero set of its Frobenius difference then give a finite set
containing every place of degree at most a given bound.
-/

@[expose] public section

namespace MaximalLinearCombinations.Weil

variable {E K : Type*} [Field E] [Field K] [Algebra E K]

namespace Place

variable (P : Place E K)

/-- The linear quotient defining the place degree agrees with the residue field of the
valuation subring. -/
noncomputable def residueLinearEquiv :
    letI : Valuation.IsTrivialOn E P.v := ⟨P.trivial_on⟩
    P.Residue ≃ₗ[E] IsLocalRing.ResidueField P.v.valuationSubring := by
  letI : Valuation.IsTrivialOn E P.v := ⟨P.trivial_on⟩
  let O := P.v.valuationSubring
  let e : P.valuationRing ≃ₗ[E] O :=
    { toFun := fun x => ⟨x, x.2⟩
      invFun := fun x => ⟨x, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let I : Ideal O := IsLocalRing.maximalIdeal O
  change P.Residue ≃ₗ[E] (O ⧸ ((I : Submodule O O).restrictScalars E))
  refine Submodule.Quotient.equiv _ _ e ?_
  ext x
  rw [Submodule.mem_map_equiv]
  change P.v (x : K) < 1 ↔ x ∈ I
  exact (Valuation.mem_maximalIdeal_iff K P.v).symm

/-- Frobenius congruence at a place whose degree divides the Frobenius exponent index. -/
theorem v_pow_card_pow_sub_lt_one_of_deg_dvd [Fintype E] (hK : IsFunctionField E K)
    {n : ℕ} (hn : P.deg ∣ n) {x : K} (hx : P.v x ≤ 1) :
    P.v (x ^ Fintype.card E ^ n - x) < 1 := by
  obtain ⟨m, rfl⟩ := hn
  let : Valuation.IsTrivialOn E P.v := ⟨P.trivial_on⟩
  let O := P.v.valuationSubring
  let S := IsLocalRing.ResidueField O
  let z : O := ⟨x, hx⟩
  have := P.finiteDimensional_residue hK
  have : FiniteDimensional E S := Module.Finite.equiv P.residueLinearEquiv
  have : Finite S := Module.finite_of_finite E
  let _ := Fintype.ofFinite S
  have hc : Fintype.card S = Fintype.card E ^ P.deg := by
    rw [Module.card_eq_pow_finrank (K := E), ← P.residueLinearEquiv.finrank_eq]
    rfl
  have hz : IsLocalRing.residue O (z ^ Fintype.card E ^ (P.deg * m) - z) = 0 := by
    rw [map_sub, map_pow, pow_mul, ← hc, FiniteField.pow_card_pow, sub_self]
  exact (Valuation.mem_maximalIdeal_iff K P.v).mp ((IsLocalRing.residue_eq_zero_iff _).mp hz)

end Place

/-- Only finitely many places have degree dividing a fixed positive integer. -/
theorem finite_places_deg_dvd [Finite E] (hK : IsFunctionField E K) {n : ℕ} (hn : 0 < n) :
    {P : Place E K | P.deg ∣ n}.Finite := by
  let _ := Fintype.ofFinite E
  obtain ⟨x, hx, _⟩ := hK.exists_transcendental
  have hnonzero : x ^ Fintype.card E ^ n - x ≠ 0 := by
    intro hz
    have heq : (Polynomial.X : Polynomial E) ^ (Fintype.card E ^ n) = Polynomial.X :=
      (transcendental_iff_injective.mp hx) (by simpa using sub_eq_zero.mp hz)
    have hdeg : Fintype.card E ^ n = 1 := by simpa using congrArg Polynomial.natDegree heq
    exact (ne_of_gt (Nat.one_lt_pow hn.ne' Fintype.one_lt_card)) hdeg
  refine ((finite_poles hK x).union (finite_zeros hK hnonzero)).subset ?_
  intro P hP
  by_cases hp : 1 < P.v x
  · exact Or.inl hp
  · exact Or.inr (P.v_pow_card_pow_sub_lt_one_of_deg_dvd hK hP (le_of_not_gt hp))

/-- Only finitely many places have degree at most a given bound. -/
theorem finite_places_deg_le [Finite E] (hK : IsFunctionField E K) (d : ℕ) :
    {P : Place E K | P.deg ≤ d}.Finite :=
  (finite_places_deg_dvd hK (Nat.factorial_pos d)).subset fun P hP =>
    Nat.dvd_factorial (P.deg_pos hK) hP

end MaximalLinearCombinations.Weil
