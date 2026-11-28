module

public import MaximalLinearCombinations.Weil.Smooth.BombieriDegree
public import MaximalLinearCombinations.Weil.Smooth.TwistedBombieri

/-!
# The twisted Bombieri estimate with Frobenius exponent `#E ^ r`

Let `E` have `q` elements and let `q ^ r = q₀ ^ 2` with `q₀ = p ^ e`.  A place `P` is
`T`-twisted when `w ^ (q ^ r) ≡ T w` modulo `m_P` for all `w ∈ L(n P₀)`.  If Riemann's inequality
holds with parameter `γ` and `γ² + 3γ + 1 < q₀`, then the twisted places `S` other than `P₀`
satisfy (`twisted_bombieri_bound_pow`)

  `∑_{P ∈ S} deg P + 1 ≤ q ^ r + (2γ + 1) q₀`.

A dimension count gives an auxiliary function `∑ xᵢ ^ q₀ yᵢ ^ (q ^ r) ≠ 0` with
`∑ xᵢ ^ q₀ T yᵢ = 0` (`exists_bombieri_auxiliary_of_linearMap_pow`), and `twisted_bombieri_count`
bounds its zeros.
-/

@[expose] public section

namespace MaximalLinearCombinations.Weil

variable {E K : Type*} [Field E] [Field K] [Algebra E K]

/-- `xʳ y ∈ L(r A + B)` for `x ∈ L(A)` and `y ∈ L(B)`. -/
private theorem pow_mul_mem_riemannRochSpace' (r : ℕ) {A B : Divisor E K} {x y : K}
    (hx : x ∈ riemannRochSpace A) (hy : y ∈ riemannRochSpace B) :
    x ^ r * y ∈ riemannRochSpace (r • A + B) := by
  have h := sum_pow_mul_pow_mem_riemannRochSpace (Finset.univ : Finset Unit) (fun _ => x)
    (fun _ => y) r 1 (fun _ _ => hx) (fun _ _ => hy)
  simpa using h

/-- **The twisted auxiliary function.** If `ℓ(r m P + B) < ℓ(m P) ℓ(n P)` and `m r < #E ^ k`,
there are `xᵢ ∈ L(m P)` and `yᵢ ∈ L(n P)` with `∑ xᵢ ^ r T yᵢ = 0` but
`∑ xᵢ ^ r yᵢ ^ (#E ^ k) ≠ 0`. -/
theorem exists_bombieri_auxiliary_of_linearMap_pow [Fintype E] (hK : IsFunctionField E K)
    (P : Place E K) (hP : P.deg = 1) (m n r k : ℕ) (hr : 0 < r)
    (hsep : m * r < Fintype.card E ^ k)
    (T : K →ₗ[E] K) (B : Divisor E K)
    (hB : ∀ y ∈ riemannRochSpace (Finsupp.single P (n : ℤ)), T y ∈ riemannRochSpace B)
    (hdim : ell (r • Finsupp.single P (m : ℤ) + B) <
      ell (Finsupp.single P (m : ℤ)) * ell (Finsupp.single P (n : ℤ))) :
    ∃ (s t : Finset ℤ) (x y : ↥s × ↥t → K),
      (∀ i, x i ∈ riemannRochSpace (Finsupp.single P (m : ℤ))) ∧
      (∀ i, y i ∈ riemannRochSpace (Finsupp.single P (n : ℤ))) ∧
      (∑ i, x i ^ r * T (y i)) = 0 ∧ (∑ i, x i ^ r * y i ^ (Fintype.card E ^ k)) ≠ 0 := by
  classical
  let D : Divisor E K := r • Finsupp.single P (m : ℤ) + B
  obtain ⟨s, x, hs, hx, _⟩ :=
    P.exists_family_injOn_ord_riemannRochSpace hK hP (Finsupp.single P (m : ℤ))
  obtain ⟨t, y, ht, hy, _⟩ :=
    P.exists_family_injOn_ord_riemannRochSpace hK hP (Finsupp.single P (n : ℤ))
  let z (i : ↥s × ↥t) : riemannRochSpace D :=
    ⟨x i.1 ^ r * T (y i.2),
      pow_mul_mem_riemannRochSpace' r (hx _ i.1.2).1 (hB _ (hy _ i.2.2).1)⟩
  let δ := Fintype.linearCombination E z
  let _ := finiteDimensional_riemannRochSpace hK D
  have hδ : Module.finrank E (riemannRochSpace D) < Module.finrank E (↥s × ↥t → E) := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_coe, Fintype.card_coe,
      hs, ht]
    exact hdim
  obtain ⟨a, ha, ha0⟩ := (LinearMap.ker δ).ne_bot_iff.mp
    (LinearMap.ker_ne_bot_of_finrank_lt hδ)
  have hrel : ∑ i : ↥s × ↥t, a i • (x i.1 ^ r * T (y i.2)) = 0 := by
    have hδa := congrArg (fun v : riemannRochSpace D => (v : K)) (LinearMap.mem_ker.mp ha)
    simpa only [δ, z, Fintype.linearCombination_apply, Submodule.coe_sum, Submodule.coe_smul,
      Submodule.coe_zero] using hδa
  refine ⟨s, t, fun i => x i.1, fun i => a i • y i.2, fun i => (hx _ i.1.2).1,
    fun i => (riemannRochSpace _).smul_mem _ (hy _ i.2.2).1, ?_, ?_⟩
  · simpa only [map_smul, mul_smul_comm] using hrel
  · have hpow (b : E) (w : K) :
        (b • w) ^ (Fintype.card E ^ k) = b • w ^ (Fintype.card E ^ k) := by
      simp only [Algebra.smul_def, mul_pow, ← map_pow, FiniteField.pow_card_pow]
    simp only [hpow, mul_smul_comm]
    exact sum_smul_pow_mul_pow_ne_zero_of_ord hK P m r _ hr hsep s t x y a hx
      (fun j hj => (hy j hj).2) ha0

/-- **The twisted Bombieri estimate with exponent `#E ^ r`.**  Let `#E ^ r = q₀ ^ 2` with
`q₀ = p ^ e`, let Riemann's inequality hold with parameter `γ`, `γ² + 3γ + 1 < q₀`, and let `P₀`
have degree one.  Let `T : K → K` be `E`-linear with `T L(n P₀) ⊆ L(B)`, where `n = q₀ + 2γ`,
`B ≥ 0` and `deg B = n`.  If `S` is a finite set of places other than `P₀` at which
`w ^ (#E ^ r) ≡ T w` for all `w ∈ L(n P₀)`, then `∑_{P ∈ S} deg P + 1 ≤ #E ^ r + (2γ + 1) q₀`. -/
theorem twisted_bombieri_bound_pow (hK : IsFunctionField E K) [Fintype E] {p e r : ℕ}
    [Fact p.Prime] [CharP E p] (hQ : Fintype.card E ^ r = p ^ (2 * e)) (γ : ℕ)
    (hR : ∀ D : Divisor E K, divisorDeg D + 1 - (γ : ℤ) ≤ (ell D : ℤ))
    (hlarge : γ ^ 2 + 3 * γ + 1 < p ^ e) {P₀ : Place E K} (hP₀ : P₀.deg = 1)
    (T : K →ₗ[E] K) (B : Divisor E K) (hB0 : 0 ≤ B)
    (hBdeg : divisorDeg B = ((p ^ e + 2 * γ : ℕ) : ℤ))
    (hTB : ∀ y ∈ riemannRochSpace (Finsupp.single P₀ ((p ^ e + 2 * γ : ℕ) : ℤ)),
      T y ∈ riemannRochSpace B)
    (S : Finset (Place E K))
    (hS : ∀ P ∈ S, P ≠ P₀ ∧ ∀ w ∈ riemannRochSpace (Finsupp.single P₀ ((p ^ e + 2 * γ : ℕ) : ℤ)),
      P.v (w ^ (Fintype.card E ^ r) - T w) < 1) :
    ∑ P ∈ S, P.deg + 1 ≤ Fintype.card E ^ r + (2 * γ + 1) * p ^ e := by
  classical
  set q₀ := p ^ e with hq₀_def
  have hq₀ : 1 ≤ q₀ := by omega
  have hqq : Fintype.card E ^ r = q₀ * q₀ := by rw [hQ, hq₀_def, ← pow_add, two_mul]
  have hsep : (q₀ - 1) * q₀ < Fintype.card E ^ r := by
    rw [hqq]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  -- the dimension inequality `ℓ(q₀ m P₀ + B) < ℓ(m P₀) ℓ(n P₀)`
  have hdim : ell (q₀ • Finsupp.single P₀ ((q₀ - 1 : ℕ) : ℤ) + B) <
      ell (Finsupp.single P₀ ((q₀ - 1 : ℕ) : ℤ)) *
        ell (Finsupp.single P₀ ((q₀ + 2 * γ : ℕ) : ℤ)) := by
    have hsingle : ∀ k : ℕ, divisorDeg (Finsupp.single P₀ (k : ℤ)) = k := fun k => by
      rw [divisorDeg_single, hP₀, Nat.cast_one, mul_one]
    have hnn : 0 ≤ q₀ • Finsupp.single P₀ ((q₀ - 1 : ℕ) : ℤ) + B :=
      add_nonneg (nsmul_nonneg (Finsupp.single_nonneg.mpr (by positivity)) _) hB0
    have h1 := ell_le_of_nonneg hK hnn
    rw [divisorDeg_add, divisorDeg_nsmul, hsingle, hBdeg] at h1
    have h2 := hR (Finsupp.single P₀ ((q₀ - 1 : ℕ) : ℤ))
    have h3 := hR (Finsupp.single P₀ ((q₀ + 2 * γ : ℕ) : ℤ))
    rw [hsingle] at h2 h3
    set a : ℤ := (ell (Finsupp.single P₀ ((q₀ - 1 : ℕ) : ℤ)) : ℤ)
    set b : ℤ := (ell (Finsupp.single P₀ ((q₀ + 2 * γ : ℕ) : ℤ)) : ℤ)
    set c : ℤ := (ell (q₀ • Finsupp.single P₀ ((q₀ - 1 : ℕ) : ℤ) + B) : ℤ)
    push_cast [Nat.cast_sub hq₀] at h1 h2 h3
    have hl : (γ : ℤ) ^ 2 + 3 * γ + 1 < q₀ := by exact_mod_cast hlarge
    have ha : (q₀ : ℤ) - γ ≤ a := by linarith
    have hb : (q₀ : ℤ) + γ + 1 ≤ b := by linarith
    have hγ : (0 : ℤ) ≤ γ := by positivity
    have hpos : (0 : ℤ) ≤ q₀ - γ := by nlinarith
    have hab : ((q₀ : ℤ) - γ) * (q₀ + γ + 1) ≤ a * b :=
      mul_le_mul ha hb (by linarith) (by linarith)
    have key : (q₀ : ℤ) * (q₀ - 1) + (q₀ + 2 * γ) + 1 < ((q₀ : ℤ) - γ) * (q₀ + γ + 1) := by
      ring_nf
      linarith
    have hc : c < a * b := by linarith
    rw [← Nat.cast_lt (α := ℤ), Nat.cast_mul]
    exact hc
  obtain ⟨s, t, x, y, hx, hy, hrel, hf0⟩ :=
    exists_bombieri_auxiliary_of_linearMap_pow hK P₀ hP₀ (q₀ - 1) (q₀ + 2 * γ) q₀ r (by omega)
      hsep T B hTB hdim
  have hcount := twisted_bombieri_count hK hQ hP₀ (q₀ - 1) (q₀ + 2 * γ) T
    Finset.univ x y (fun i _ => hx i) (fun i _ => hy i) hrel hf0 S hS
  have hc : q₀ * ∑ P ∈ S, P.deg ≤ q₀ * ((q₀ - 1) + q₀ * (q₀ + 2 * γ)) := by
    have h : q₀ * ∑ P ∈ S, P.deg ≤ q₀ * (q₀ - 1) + Fintype.card E ^ r * (q₀ + 2 * γ) := by
      exact_mod_cast hcount
    rw [hqq] at h
    exact h.trans_eq (by ring)
  have hc' := Nat.le_of_mul_le_mul_left hc (by omega)
  have e1 : q₀ * (q₀ + 2 * γ) = q₀ * q₀ + 2 * γ * q₀ := by ring
  have e2 : (2 * γ + 1) * q₀ = 2 * γ * q₀ + q₀ := by ring
  rw [hqq, e2]
  omega

end MaximalLinearCombinations.Weil
