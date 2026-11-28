module

public import MaximalLinearCombinations.Weil.Smooth.PoleDivisor
public import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.FieldTheory.Finiteness
import Mathlib.RingTheory.Finiteness.Cardinality

/-!
# Counting effective divisors in a linear system

The nonzero sections of a Riemann–Roch space, up to multiplication by a
nonzero constant, correspond to the effective divisors in its divisor class.
-/

@[expose] public section

namespace MaximalLinearCombinations.Weil

variable {E K : Type*} [Field E] [Field K] [Algebra E K]

/-- The complete linear system of `D` consists of the effective divisors linearly equivalent
to `D`. -/
def linearSystem (D : Divisor E K) : Set (Divisor E K) :=
  {B | 0 ≤ B ∧ ∃ x : K, x ≠ 0 ∧ B = D + principalDivisor x}

/-- Two nonzero functions have the same divisor exactly when they differ by a constant. -/
theorem principalDivisor_eq_iff_exists_smul (hK : IsFunctionField E K) {x y : K}
    (hx : x ≠ 0) (hy : y ≠ 0) :
    principalDivisor (E := E) x = principalDivisor y ↔ ∃ a : E, a • y = x := by
  constructor
  · intro h
    have hxy : x / y ∈ riemannRochSpace (0 : Divisor E K) := by
      refine mem_riemannRochSpace.mpr fun P => ?_
      have hv : P.v x = P.v y := by
        rw [P.v_eq_exp_ord hx, P.v_eq_exp_ord hy, ← principalDivisor_apply hK hx,
          ← principalDivisor_apply hK hy, h]
      rw [map_div₀, hv, div_self (P.v_ne_zero hy), Finsupp.zero_apply, WithZero.exp_zero]
    rw [riemannRochSpace_zero hK, LinearMap.mem_range] at hxy
    obtain ⟨a, ha⟩ := hxy
    exact ⟨a, by rw [Algebra.smul_def]; exact (eq_div_iff hy).mp ha⟩
  · rintro ⟨a, rfl⟩
    have ha : a ≠ 0 := fun h => hx (by simp [h])
    ext P
    rw [principalDivisor_apply hK hx, principalDivisor_apply hK hy, Algebra.smul_def,
      P.ord_mul ((map_ne_zero (algebraMap E K)).mpr ha) hy, P.ord_algebraMap ha, zero_add]

/-- The complete linear system is the projectivization of the Riemann–Roch space. -/
noncomputable def projectivizationEquivLinearSystem (hK : IsFunctionField E K) (D : Divisor E K) :
    Projectivization E (riemannRochSpace D) ≃ linearSystem D := by
  have hne {s : riemannRochSpace D} (hs : s ≠ 0) : (s : K) ≠ 0 := mt Submodule.coe_eq_zero.mp hs
  let onVectors (x : {x : riemannRochSpace D // x ≠ 0}) : linearSystem D :=
    ⟨D + principalDivisor (x.val : K),
      (mem_riemannRochSpace_iff_effective hK (hne x.property)).mp x.val.property,
      x.val, hne x.property, rfl⟩
  have hscale (x y : {x : riemannRochSpace D // x ≠ 0}) (a : E)
      (h : x.val = a • y.val) : onVectors x = onVectors y := by
    have hp := (principalDivisor_eq_iff_exists_smul hK (hne x.property)
      (hne y.property)).mpr ⟨a, (congrArg Subtype.val h).symm⟩
    exact Subtype.ext (congrArg (D + ·) hp)
  let f := Projectivization.lift onVectors hscale
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro a b
    induction a using Projectivization.ind with
    | h x hx =>
      induction b using Projectivization.ind with
      | h y hy =>
        intro h
        have hp : principalDivisor (E := E) (x : K) = principalDivisor (y : K) :=
          add_left_cancel (congrArg Subtype.val h)
        obtain ⟨t, ht⟩ := (principalDivisor_eq_iff_exists_smul hK (hne hx) (hne hy)).mp hp
        exact (Projectivization.mk_eq_mk_iff' E x y hx hy).mpr ⟨t, Subtype.ext ht⟩
  · rintro ⟨B, hB, x, hx, rfl⟩
    let s : riemannRochSpace D := ⟨x, (mem_riemannRochSpace_iff_effective hK hx).mpr hB⟩
    have hs : s ≠ 0 := fun h => hx (congrArg Subtype.val h)
    exact ⟨Projectivization.mk E s hs, Subtype.ext rfl⟩

/-- Over a finite field of order `q`, the complete linear system has
`(q ^ ℓ(D) - 1) / (q - 1)` elements. -/
theorem ncard_linearSystem [Finite E] (hK : IsFunctionField E K) (D : Divisor E K) :
    (linearSystem D).ncard = (Nat.card E ^ ell D - 1) / (Nat.card E - 1) := by
  have := finiteDimensional_riemannRochSpace hK D
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr (projectivizationEquivLinearSystem hK D),
    Projectivization.card'', Module.natCard_eq_pow_finrank (K := E), ell]

end MaximalLinearCombinations.Weil
