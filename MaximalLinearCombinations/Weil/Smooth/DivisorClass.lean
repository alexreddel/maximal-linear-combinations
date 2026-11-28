module

public import MaximalLinearCombinations.Weil.Smooth.RiemannRochIndex
public import MaximalLinearCombinations.Weil.Smooth.BoundedPlaceDegree

/-!
# Principal divisors and linear equivalence

* `(x y) = (x) + (y)`, `(x⁻¹) = -(x)` and `(1) = 0` for principal divisors.
* `ℓ(D + (x)) = ℓ(D)`: linearly equivalent divisors have isomorphic Riemann–Roch spaces.
* `L(D) = 0` when `deg D < 0` (Stichtenoth, Corollary 1.4.12).

Divisor classes and their counts are in `DivisorClasses.lean`.
-/

@[expose] public section

namespace MaximalLinearCombinations.Weil

variable {E K : Type*} [Field E] [Field K] [Algebra E K]

/-! ### Principal divisors -/

theorem principalDivisor_mul (hK : IsFunctionField E K) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    principalDivisor (E := E) (x * y) = principalDivisor x + principalDivisor y := by
  ext P
  rw [Finsupp.add_apply, principalDivisor_apply hK (mul_ne_zero hx hy),
    principalDivisor_apply hK hx, principalDivisor_apply hK hy, P.ord_mul hx hy]

theorem principalDivisor_inv (hK : IsFunctionField E K) {x : K} (hx : x ≠ 0) :
    principalDivisor (E := E) x⁻¹ = -principalDivisor x := by
  ext P
  rw [Finsupp.neg_apply, principalDivisor_apply hK (inv_ne_zero hx),
    principalDivisor_apply hK hx, P.ord_inv]

theorem principalDivisor_one (hK : IsFunctionField E K) :
    principalDivisor (E := E) (1 : K) = 0 := by
  ext P
  rw [principalDivisor_apply hK one_ne_zero, P.ord_one, Finsupp.coe_zero, Pi.zero_apply]

/-! ### Riemann–Roch spaces of linearly equivalent divisors -/

theorem mem_riemannRochSpace_add_principalDivisor (hK : IsFunctionField E K) {x : K}
    (hx : x ≠ 0) (D : Divisor E K) (z : K) :
    z ∈ riemannRochSpace (D + principalDivisor x) ↔ x * z ∈ riemannRochSpace D := by
  rw [mem_riemannRochSpace, mem_riemannRochSpace]
  refine forall_congr' fun P => ?_
  rw [Finsupp.add_apply, principalDivisor_apply hK hx, map_mul, P.v_eq_exp_ord hx, mul_comm,
    ← le_div_iff₀ WithZero.exp_pos, ← WithZero.exp_sub, sub_neg_eq_add]

/-- `L(D + (x)) = x⁻¹ L(D)`, so `ℓ(D + (x)) = ℓ(D)`. -/
theorem ell_add_principalDivisor (hK : IsFunctionField E K) {x : K} (hx : x ≠ 0)
    (D : Divisor E K) : ell (D + principalDivisor x) = ell D := by
  have hmap : (riemannRochSpace (D + principalDivisor x)).map (LinearMap.mulLeft E x) =
      riemannRochSpace D := by
    ext z
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact (mem_riemannRochSpace_add_principalDivisor hK hx D w).mp hw
    · intro hz
      refine ⟨x⁻¹ * z, ?_, ?_⟩
      · rw [mem_riemannRochSpace_add_principalDivisor hK hx, ← mul_assoc, mul_inv_cancel₀ hx,
          one_mul]
        exact hz
      · rw [LinearMap.mulLeft_apply, ← mul_assoc, mul_inv_cancel₀ hx, one_mul]
  have hinj : Function.Injective (LinearMap.mulLeft E x) := mul_right_injective₀ hx
  rw [ell, ell, ← hmap]
  exact (Submodule.equivMapOfInjective _ hinj _).finrank_eq

/-- An element of `L(D)` makes `D + (x)` effective. -/
theorem nonneg_add_principalDivisor_of_mem (hK : IsFunctionField E K) {D : Divisor E K} {x : K}
    (hx : x ≠ 0) (hxD : x ∈ riemannRochSpace D) : 0 ≤ D + principalDivisor x := by
  intro P
  have h := (mem_riemannRochSpace.mp hxD) P
  rw [P.v_le_exp_iff hx] at h
  rw [Finsupp.coe_zero, Pi.zero_apply, Finsupp.add_apply, principalDivisor_apply hK hx]
  omega

/-- **`L(D) = 0` for `deg D < 0`** (Stichtenoth, Corollary 1.4.12). -/
theorem riemannRochSpace_eq_bot_of_deg_neg (hK : IsFunctionField E K) {D : Divisor E K}
    (hD : divisorDeg D < 0) : riemannRochSpace D = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hxD
  by_contra hx
  have h := divisorDeg_nonneg (nonneg_add_principalDivisor_of_mem hK hx hxD)
  rw [divisorDeg_add, divisorDeg_principalDivisor hK hx] at h
  omega

theorem ell_eq_zero_of_deg_neg (hK : IsFunctionField E K) {D : Divisor E K}
    (hD : divisorDeg D < 0) : ell D = 0 := by
  rw [ell, riemannRochSpace_eq_bot_of_deg_neg hK hD, finrank_bot]

end MaximalLinearCombinations.Weil
