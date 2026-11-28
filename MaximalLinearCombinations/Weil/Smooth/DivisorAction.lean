module

public import MaximalLinearCombinations.Weil.Smooth.PlaceTransport
public import MaximalLinearCombinations.Weil.Smooth.TwistedBombieriPow

/-!
# Automorphisms acting on divisors

An `E`-automorphism `σ` of `K` moves places (`PlaceTransport.lean`) and hence divisors:
`σ D` has coefficient `D P` at `σ • P`.  It preserves degrees and `σ (L(D)) = L(σ D)`.

As an application, the twisted Bombieri bound `twisted_bombieri_bound_pow` holds for `T = σ`
with the Frobenius-type hypothesis `w^Q ≡ σ w (mod P)` for every `w` regular at `P`
(`twisted_bombieri_bound_algEquiv`).
-/

@[expose] public section

namespace MaximalLinearCombinations.Weil

variable {E K : Type*} [Field E] [Field K] [Algebra E K]

/-- The image `σ D` of a divisor under an automorphism: its coefficient at `σ • P` is `D P`. -/
noncomputable def Divisor.mapAlgEquiv (σ : K ≃ₐ[E] K) (D : Divisor E K) : Divisor E K :=
  D.mapDomain (σ • ·)

theorem Divisor.mapAlgEquiv_apply_smul (σ : K ≃ₐ[E] K) (D : Divisor E K) (P : Place E K) :
    Divisor.mapAlgEquiv σ D (σ • P) = D P :=
  Finsupp.mapDomain_apply_of_injective (MulAction.injective σ) D P

theorem Divisor.mapAlgEquiv_apply (σ : K ≃ₐ[E] K) (D : Divisor E K) (Q : Place E K) :
    Divisor.mapAlgEquiv σ D Q = D (σ⁻¹ • Q) := by
  conv_lhs => rw [← smul_inv_smul σ Q]
  exact Divisor.mapAlgEquiv_apply_smul σ D _

theorem Divisor.mapAlgEquiv_single (σ : K ≃ₐ[E] K) (P : Place E K) (n : ℤ) :
    Divisor.mapAlgEquiv σ (Finsupp.single P n) = Finsupp.single (σ • P) n :=
  Finsupp.mapDomain_single

/-- `σ y ∈ L(σ D)` if and only if `y ∈ L(D)`. -/
theorem algEquiv_mem_riemannRochSpace_iff (σ : K ≃ₐ[E] K) (D : Divisor E K) (y : K) :
    σ y ∈ riemannRochSpace (Divisor.mapAlgEquiv σ D) ↔ y ∈ riemannRochSpace D := by
  rw [mem_riemannRochSpace, mem_riemannRochSpace]
  constructor
  · intro h P
    have := h (σ • P)
    rwa [Divisor.mapAlgEquiv_apply_smul, Place.v_smul, AlgEquiv.symm_apply_apply] at this
  · intro h Q
    rw [Divisor.mapAlgEquiv_apply]
    conv_lhs => rw [← smul_inv_smul σ Q]
    rw [Place.v_smul, AlgEquiv.symm_apply_apply]
    exact h _

/-- **The twisted Bombieri bound for an automorphism.**  If `#E ^ r = p ^ (2e)` with
`γ² + 3γ + 1 < p ^ e`, `P₀` is a place of degree one, and `S` is a finite set of places
`P ≠ P₀` at which `w ^ (#E ^ r) ≡ σ w (mod P)` for every `w` regular at `P`, then
`∑_{P ∈ S} deg P + 1 ≤ #E ^ r + (2γ + 1) p ^ e`. -/
theorem twisted_bombieri_bound_algEquiv (hK : IsFunctionField E K) [Fintype E] {p e r : ℕ}
    [Fact p.Prime] [CharP E p] (hQ : Fintype.card E ^ r = p ^ (2 * e)) (γ : ℕ)
    (hR : ∀ D : Divisor E K, divisorDeg D + 1 - (γ : ℤ) ≤ (ell D : ℤ))
    (hlarge : γ ^ 2 + 3 * γ + 1 < p ^ e) {P₀ : Place E K} (hP₀ : P₀.deg = 1)
    (σ : K ≃ₐ[E] K) (S : Finset (Place E K))
    (hS : ∀ P ∈ S, P ≠ P₀ ∧ ∀ w : K, P.v w ≤ 1 → P.v (w ^ (Fintype.card E ^ r) - σ w) < 1) :
    ∑ P ∈ S, P.deg + 1 ≤ Fintype.card E ^ r + (2 * γ + 1) * p ^ e := by
  classical
  set n : ℤ := ((p ^ e + 2 * γ : ℕ) : ℤ)
  refine twisted_bombieri_bound_pow hK hQ γ hR hlarge hP₀ σ.toLinearMap
    (Finsupp.single (σ • P₀) n) ?_ ?_ ?_ S ?_
  · intro Q
    rw [Finsupp.coe_zero, Pi.zero_apply, Finsupp.single_apply]
    split_ifs <;> omega
  · rw [divisorDeg_single, Place.deg_smul, hP₀, Nat.cast_one, mul_one]
  · intro y hy
    rw [← Divisor.mapAlgEquiv_single]
    exact (algEquiv_mem_riemannRochSpace_iff σ _ y).mpr hy
  · intro P hP
    refine ⟨(hS P hP).1, fun w hw => (hS P hP).2 w ?_⟩
    have := (mem_riemannRochSpace.mp hw) P
    rwa [Finsupp.single_eq_of_ne (hS P hP).1, WithZero.exp_zero] at this

end MaximalLinearCombinations.Weil
