module

public import MaximalLinearCombinations.Weil.Smooth.BombieriCount
public import MaximalLinearCombinations.Weil.Smooth.OrderBasis
public import MaximalLinearCombinations.Weil.Smooth.PowerIndependence
public import MaximalLinearCombinations.Weil.Smooth.BoundedPlaceDegree

/-!
# Bombieri's estimate for places of degree dividing `r`

Let `E` be finite with `q` elements and let `r ≥ 1` be such that `q ^ r = q₀ ^ 2` with
`q₀ = p ^ e` a power of the characteristic.  Every function regular at a place `P` whose degree
divides `r` satisfies the Frobenius congruence `z ^ (q ^ r) ≡ z` modulo `m_P`
(`Place.v_pow_card_pow_sub_lt_one_of_deg_dvd`).  So Bombieri's argument runs over `K` itself,
with the exponent `Q = q ^ r` in place of `q`, and counts these places with their degrees:

  `∑_{P ∈ T} deg P ≤ q ^ r + (2 γ + 1) q₀`   (`bombieri_bound_deg_dvd'`)

for every finite set `T` of places of degree dividing `r`, as soon as `K` has a place of degree
one, Riemann's inequality holds with parameter `γ`, and `γ² + 3γ + 1 < q₀`.  For
`T = {P | deg P ∣ r}` the left side is the number `N_r` of degree-one places of the constant
field extension of degree `r`, so this is the upper half of `|N_r - (q ^ r + 1)| ≤ C q ^ (r / 2)`.

The steps:

* `Place.v_sum_pow_mul_pow_le_of_frobenius`: the auxiliary function vanishes to order `q₀` at
  any place where the Frobenius congruence with exponent `Q = q₀ ^ 2` holds;
* `exists_bombieri_auxiliary_pow`: a nonzero auxiliary function with exponent `#E ^ k` exists;
* `bombieri_count_deg_dvd`: the degree-weighted count of its zeros.
-/

@[expose] public section

namespace MaximalLinearCombinations.Weil

variable {E K : Type*} [Field E] [Field K] [Algebra E K]

namespace Place

variable (P : Place E K)

/-- **Vanishing of the auxiliary function** at a place where the Frobenius congruence with
exponent `Q = (p ^ e) ^ 2` holds: if the `xᵢ, yᵢ` are regular at `P` and `∑ xᵢ ^ q₀ yᵢ = 0`,
then `f = ∑ xᵢ ^ q₀ yᵢ ^ Q` satisfies `v_P(f) ≤ exp (-q₀)`. -/
theorem v_sum_pow_mul_pow_le_of_frobenius {p e : ℕ} [Fact p.Prime] [CharP E p] {Q : ℕ}
    (hQ : Q = p ^ (2 * e)) (hfrob : ∀ z : K, P.v z ≤ 1 → P.v (z ^ Q - z) < 1) {ι : Type*}
    (s : Finset ι) (x y : ι → K) (hx : ∀ i ∈ s, P.v (x i) ≤ 1) (hy : ∀ i ∈ s, P.v (y i) ≤ 1)
    (hrel : ∑ i ∈ s, x i ^ p ^ e * y i = 0) :
    P.v (∑ i ∈ s, x i ^ p ^ e * y i ^ Q) ≤ WithZero.exp (-(p ^ e : ℕ) : ℤ) := by
  have : CharP K p := charP_of_injective_algebraMap (algebraMap E K).injective p
  set f := ∑ i ∈ s, x i ^ p ^ e * y i ^ Q with hf
  -- `f ≡ ∑ xᵢ ^ q₀ yᵢ = 0` modulo `m_P`
  have hf1 : P.v f < 1 := by
    have heq : f = ∑ i ∈ s, x i ^ p ^ e * (y i ^ Q - y i) := by
      rw [hf, ← sub_zero (∑ i ∈ s, x i ^ p ^ e * y i ^ Q), ← hrel, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [heq]
    refine P.v.map_sum_lt one_ne_zero fun i hi => ?_
    rw [map_mul, map_pow]
    calc P.v (x i) ^ p ^ e * P.v (y i ^ Q - y i)
        ≤ 1 * P.v (y i ^ Q - y i) := mul_le_mul_left (pow_le_one' (hx i hi) _) _
      _ < 1 := by rw [one_mul]; exact hfrob _ (hy i hi)
  -- `f = g ^ q₀` with `g = ∑ xᵢ yᵢ ^ q₀`
  set g := ∑ i ∈ s, x i * y i ^ p ^ e
  have hfg : f = g ^ p ^ e := by
    rw [sum_pow_char_pow]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pow, ← pow_mul, hQ, ← sq, ← pow_mul, mul_comm 2 e]
  have hg1 : P.v g < 1 := by
    by_contra h
    rw [not_lt] at h
    have := one_le_pow_of_one_le' h (p ^ e)
    rw [← map_pow, ← hfg] at this
    exact absurd hf1 (not_lt.mpr this)
  rw [hfg, map_pow]
  calc P.v g ^ p ^ e ≤ WithZero.exp (-1) ^ p ^ e :=
        pow_le_pow_left₀ zero_le (WithZero.le_exp_neg_one_of_lt_one hg1) _
    _ = WithZero.exp (-(p ^ e : ℕ) : ℤ) := by
        rw [← WithZero.exp_nsmul, nsmul_eq_mul, mul_neg_one]

/-- **Vanishing at places of degree dividing `r`.** If `#E ^ r = p ^ (2 e)`, `P.deg ∣ r`, the
`xᵢ, yᵢ` are regular at `P`, `∑ xᵢ ^ q₀ yᵢ = 0` and `f = ∑ xᵢ ^ q₀ yᵢ ^ (#E ^ r) ≠ 0`, then
`ord_P f ≥ q₀`. -/
theorem le_ord_sum_pow_mul_pow_of_deg_dvd [Fintype E] (hK : IsFunctionField E K) {p e r : ℕ}
    [Fact p.Prime] [CharP E p] (hQ : Fintype.card E ^ r = p ^ (2 * e)) (hdeg : P.deg ∣ r)
    {ι : Type*} (s : Finset ι) (x y : ι → K) (hx : ∀ i ∈ s, P.v (x i) ≤ 1)
    (hy : ∀ i ∈ s, P.v (y i) ≤ 1) (hrel : ∑ i ∈ s, x i ^ p ^ e * y i = 0)
    (hf0 : ∑ i ∈ s, x i ^ p ^ e * y i ^ (Fintype.card E ^ r) ≠ 0) :
    ((p ^ e : ℕ) : ℤ) ≤ P.ord (∑ i ∈ s, x i ^ p ^ e * y i ^ (Fintype.card E ^ r)) := by
  have h := P.v_sum_pow_mul_pow_le_of_frobenius hQ
    (fun z hz => P.v_pow_card_pow_sub_lt_one_of_deg_dvd hK hdeg hz) s x y hx hy hrel
  rwa [P.v_le_exp_iff hf0, neg_neg] at h

end Place

/-- A nonzero element of `L(m P)` satisfies `-m ≤ ord_P x ≤ 0`. -/
private theorem ord_mem_riemannRochSpace_single (hK : IsFunctionField E K) (P : Place E K)
    (m : ℕ) {x : K} (hx : x ∈ riemannRochSpace (Finsupp.single P (m : ℤ)))
    (hx0 : x ≠ 0) : -(m : ℤ) ≤ P.ord x ∧ P.ord x ≤ 0 := by
  have hv := mem_riemannRochSpace.mp hx
  refine ⟨(P.v_le_exp_iff hx0 _).mp (by simpa using hv P), ?_⟩
  by_contra! hpos
  have hx' : x ∈ riemannRochSpace (0 : Divisor E K) := by
    rw [mem_riemannRochSpace]
    intro Q
    by_cases hQP : Q = P
    · subst Q
      simpa using (P.v_le_one_iff hx0).mpr hpos.le
    · simpa [Finsupp.single_apply, hQP] using hv Q
  rw [riemannRochSpace_zero hK, LinearMap.mem_range] at hx'
  obtain ⟨a, rfl⟩ := hx'
  have ha : a ≠ 0 := by
    rintro rfl
    exact hx0 (map_zero _)
  exact hpos.ne' (P.ord_algebraMap ha)

private theorem pow_mul_mem_riemannRochSpace_single (P : Place E K) (m n r : ℕ) {x y : K}
    (hx : x ∈ riemannRochSpace (Finsupp.single P (m : ℤ)))
    (hy : y ∈ riemannRochSpace (Finsupp.single P (n : ℤ))) :
    x ^ r * y ∈ riemannRochSpace (Finsupp.single P ((m * r + n : ℕ) : ℤ)) := by
  classical
  rw [mem_riemannRochSpace]
  intro Q
  have hx' := mem_riemannRochSpace.mp hx Q
  have hy' := mem_riemannRochSpace.mp hy Q
  rw [map_mul, map_pow]
  by_cases hQP : Q = P
  · subst Q
    simp only [Finsupp.single_eq_same] at hx' hy' ⊢
    refine (mul_le_mul' (pow_le_pow_left' hx' r) hy').trans_eq ?_
    rw [← WithZero.exp_nsmul, ← WithZero.exp_add]
    congr 1
    simp [mul_comm]
  · simp only [Finsupp.single_apply, Ne.symm hQP, ite_false, WithZero.exp_zero] at hx' hy' ⊢
    simpa using mul_le_mul' (pow_le_pow_left' hx' r) hy'

/-- With distinct-order families, `∑ aᵢⱼ xᵢ ^ r yⱼ ^ Q ≠ 0` for `a ≠ 0` as soon as `m r < Q`. -/
theorem sum_smul_pow_mul_pow_ne_zero_of_ord (hK : IsFunctionField E K)
    (P : Place E K) (m r Q : ℕ) (hr : 0 < r) (hsep : m * r < Q)
    (s t : Finset ℤ) (x y : ℤ → K) (a : ↥s × ↥t → E)
    (hx : ∀ i ∈ s, x i ∈ riemannRochSpace (Finsupp.single P (m : ℤ)) ∧
      x i ≠ 0 ∧ P.ord (x i) = i)
    (hy : ∀ j ∈ t, y j ≠ 0 ∧ P.ord (y j) = j) (ha : a ≠ 0) :
    (∑ i : ↥s × ↥t, a i • (x i.1 ^ r * y i.2 ^ Q)) ≠ 0 := by
  classical
  let z (i : ↥s × ↥t) : K := a i • (x i.1 ^ r * y i.2 ^ Q)
  let u : Finset (↥s × ↥t) := Finset.univ.filter fun i => a i ≠ 0
  have hane {i} (hi : i ∈ u) : a i ≠ 0 := (Finset.mem_filter.mp hi).2
  have hu : u.Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  have hzx (i : ↥s × ↥t) : x i.1 ^ r ≠ 0 := pow_ne_zero _ (hx _ i.1.2).2.1
  have hzy (i : ↥s × ↥t) : y i.2 ^ Q ≠ 0 := pow_ne_zero _ (hy _ i.2.2).1
  have hz {i} (hi : i ∈ u) : z i ≠ 0 :=
    smul_ne_zero (hane hi) (mul_ne_zero (hzx i) (hzy i))
  have hord {i} (hi : i ∈ u) :
      P.ord (z i) = (r : ℤ) * (i.1 : ℤ) + (Q : ℤ) * (i.2 : ℤ) := by
    dsimp only [z]
    rw [P.ord_smul (hane hi) (mul_ne_zero (hzx i) (hzy i)), P.ord_mul (hzx i) (hzy i),
      P.ord_pow, P.ord_pow, (hx _ i.1.2).2.2, (hy _ i.2.2).2]
  have hwindow (i : ↥s) :
      -((m : ℤ) * r) ≤ (r : ℤ) * (i : ℤ) ∧
        (r : ℤ) * (i : ℤ) < -((m : ℤ) * r) + Q := by
    obtain ⟨hlo, hhi⟩ := ord_mem_riemannRochSpace_single hK P m (hx _ i.2).1 (hx _ i.2).2.1
    rw [(hx _ i.2).2.2] at hlo hhi
    have hr0 : (0 : ℤ) ≤ (r : ℤ) := by positivity
    have hml : (m : ℤ) * r < (Q : ℤ) := by exact_mod_cast hsep
    have h1 := mul_le_mul_of_nonneg_left hlo hr0
    have h2 := mul_nonpos_of_nonneg_of_nonpos hr0 hhi
    constructor <;> linarith
  have hinj : Set.InjOn (fun i => P.ord (z i)) u := by
    intro i hi j hj hij
    change P.ord (z i) = P.ord (z j) at hij
    rw [hord hi, hord hj] at hij
    have hyij : (i.2 : ℤ) = (j.2 : ℤ) := by
      apply Place.eq_of_mul_add_eq_mul_add (hwindow i.1) (hwindow j.1)
      linarith
    have hxeq : (r : ℤ) * (i.1 : ℤ) = (r : ℤ) * (j.1 : ℤ) := by
      rw [hyij] at hij
      omega
    have hr0 : (r : ℤ) ≠ 0 := by exact_mod_cast hr.ne'
    exact Prod.ext (Subtype.ext (mul_left_cancel₀ hr0 hxeq)) (Subtype.ext hyij)
  have hsum : ∑ i ∈ u, z i = ∑ i, z i := by
    apply Finset.sum_filter_of_ne
    intro i _ hi ha0
    exact hi (by simp [z, ha0])
  have hnz := P.sum_ne_zero_of_injOn_ord hu z (fun _ hi => hz hi) hinj
  rwa [hsum] at hnz

/-- **The auxiliary function with exponent `#E ^ k`.** If `ℓ((m r + n) P) < ℓ(m P) ℓ(n P)` and
`m r < #E ^ k`, there are `xᵢ ∈ L(m P)` and `yᵢ ∈ L(n P)` with `∑ xᵢ ^ r yᵢ = 0` and
`∑ xᵢ ^ r yᵢ ^ (#E ^ k) ≠ 0`. -/
theorem exists_bombieri_auxiliary_pow [Fintype E] (hK : IsFunctionField E K)
    (P : Place E K) (hP : P.deg = 1) (m n r k : ℕ) (hr : 0 < r)
    (hsep : m * r < Fintype.card E ^ k)
    (hdim : ell (Finsupp.single P ((m * r + n : ℕ) : ℤ)) <
      ell (Finsupp.single P (m : ℤ)) * ell (Finsupp.single P (n : ℤ))) :
    ∃ (s t : Finset ℤ) (x y : ↥s × ↥t → K),
      (∀ i, x i ∈ riemannRochSpace (Finsupp.single P (m : ℤ))) ∧
      (∀ i, y i ∈ riemannRochSpace (Finsupp.single P (n : ℤ))) ∧
      (∑ i, x i ^ r * y i) = 0 ∧ (∑ i, x i ^ r * y i ^ (Fintype.card E ^ k)) ≠ 0 := by
  classical
  let D : Divisor E K := Finsupp.single P ((m * r + n : ℕ) : ℤ)
  obtain ⟨s, x, hs, hx, _⟩ :=
    P.exists_family_injOn_ord_riemannRochSpace hK hP (Finsupp.single P (m : ℤ))
  obtain ⟨t, y, ht, hy, _⟩ :=
    P.exists_family_injOn_ord_riemannRochSpace hK hP (Finsupp.single P (n : ℤ))
  let z (i : ↥s × ↥t) : riemannRochSpace D :=
    ⟨x i.1 ^ r * y i.2, pow_mul_mem_riemannRochSpace_single P m n r (hx _ i.1.2).1 (hy _ i.2.2).1⟩
  let δ := Fintype.linearCombination E z
  let _ := finiteDimensional_riemannRochSpace hK D
  have hδ : Module.finrank E (riemannRochSpace D) < Module.finrank E (↥s × ↥t → E) := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_coe, Fintype.card_coe,
      hs, ht]
    exact hdim
  obtain ⟨a, ha, ha0⟩ := (LinearMap.ker δ).ne_bot_iff.mp
    (LinearMap.ker_ne_bot_of_finrank_lt hδ)
  have hrel : ∑ i : ↥s × ↥t, a i • (x i.1 ^ r * y i.2) = 0 := by
    have hδa := congrArg (fun v : riemannRochSpace D => (v : K)) (LinearMap.mem_ker.mp ha)
    simpa only [δ, z, Fintype.linearCombination_apply, Submodule.coe_sum, Submodule.coe_smul,
      Submodule.coe_zero] using hδa
  refine ⟨s, t, fun i => x i.1, fun i => a i • y i.2, fun i => (hx _ i.1.2).1,
    fun i => (riemannRochSpace _).smul_mem _ (hy _ i.2.2).1, ?_, ?_⟩
  · simpa only [mul_smul_comm] using hrel
  · have hpow (b : E) (w : K) :
        (b • w) ^ (Fintype.card E ^ k) = b • w ^ (Fintype.card E ^ k) := by
      simp only [Algebra.smul_def, mul_pow, ← map_pow, FiniteField.pow_card_pow]
    simp only [hpow, mul_smul_comm]
    exact sum_smul_pow_mul_pow_ne_zero_of_ord hK P m r _ hr hsep s t x y a hx
      (fun j hj => (hy j hj).2) ha0

/-- **Bombieri's count for places of degree dividing `r`.** A nonzero auxiliary function
`∑ xᵢ ^ q₀ yᵢ ^ (q ^ r)` with `xᵢ ∈ L(m P₀)`, `yᵢ ∈ L(n P₀)` and `∑ xᵢ ^ q₀ yᵢ = 0`, where
`q ^ r = q₀ ^ 2`, bounds the places of degree dividing `r` other than `P₀`, with their degrees:
`q₀ ∑_{P ∈ T} deg P ≤ q₀ m + q ^ r n`. -/
theorem bombieri_count_deg_dvd (hK : IsFunctionField E K) [Fintype E] {p e r : ℕ}
    [Fact p.Prime] [CharP E p] (hQ : Fintype.card E ^ r = p ^ (2 * e)) {P₀ : Place E K}
    (hP₀ : P₀.deg = 1) (m n : ℕ) {ι : Type*} (s : Finset ι) (x y : ι → K)
    (hx : ∀ i ∈ s, x i ∈ riemannRochSpace (Finsupp.single P₀ (m : ℤ)))
    (hy : ∀ i ∈ s, y i ∈ riemannRochSpace (Finsupp.single P₀ (n : ℤ)))
    (hrel : ∑ i ∈ s, x i ^ p ^ e * y i = 0)
    (hf0 : ∑ i ∈ s, x i ^ p ^ e * y i ^ (Fintype.card E ^ r) ≠ 0)
    (T : Finset (Place E K)) (hT : ∀ P ∈ T, P.deg ∣ r) (hP₀T : P₀ ∉ T) :
    ((p ^ e : ℕ) : ℤ) * ∑ P ∈ T, (P.deg : ℤ) ≤
      (p ^ e : ℕ) * m + (Fintype.card E ^ r : ℕ) * n := by
  set D : Divisor E K := (p ^ e) • Finsupp.single P₀ (m : ℤ) +
    (Fintype.card E ^ r) • Finsupp.single P₀ (n : ℤ) with hDdef
  have hfD := sum_pow_mul_pow_mem_riemannRochSpace s x y (p ^ e) (Fintype.card E ^ r) hx hy
  have hD : 0 ≤ D := add_nonneg (nsmul_nonneg (Finsupp.single_nonneg.mpr (by positivity)) _)
    (nsmul_nonneg (Finsupp.single_nonneg.mpr (by positivity)) _)
  have hm : ∀ P ∈ T, ((p ^ e : ℕ) : ℤ) ≤
      P.ord (∑ i ∈ s, x i ^ p ^ e * y i ^ (Fintype.card E ^ r)) := fun P hPT => by
    have hne : P ≠ P₀ := fun h => hP₀T (h ▸ hPT)
    exact P.le_ord_sum_pow_mul_pow_of_deg_dvd hK hQ (hT P hPT) s x y
      (fun i hi => v_le_one_of_mem_riemannRochSpace_single hne (hx i hi))
      (fun i hi => v_le_one_of_mem_riemannRochSpace_single hne (hy i hi)) hrel hf0
  have h := sum_vanishing_mul_deg_le_divisorDeg hK hf0 hD hfD T (fun _ => ((p ^ e : ℕ) : ℤ)) hm
  have hdegD : divisorDeg D = (p ^ e : ℕ) * m + (Fintype.card E ^ r : ℕ) * n := by
    rw [hDdef, divisorDeg_add, divisorDeg_nsmul, divisorDeg_nsmul, divisorDeg_single,
      divisorDeg_single, hP₀]
    push_cast
    ring
  rw [hdegD] at h
  rwa [Finset.mul_sum]

/-- **Bombieri's estimate for places of degree dividing `r`**, sharp form.  Let `#E ^ r = q₀ ^ 2`
with `q₀ = p ^ e`, let Riemann's inequality hold with parameter `γ`, `γ² + 3γ + 1 < q₀`, and let
`P₀` be a place of degree one.  Then every finite set `T` of places of degree dividing `r`
satisfies `∑_{P ∈ T} deg P ≤ q ^ r + (2γ + 1) q₀`. -/
theorem bombieri_bound_deg_dvd' (hK : IsFunctionField E K) [Fintype E] {p e r : ℕ}
    [Fact p.Prime] [CharP E p] (hQ : Fintype.card E ^ r = p ^ (2 * e)) (γ : ℕ)
    (hR : ∀ D : Divisor E K, divisorDeg D + 1 - (γ : ℤ) ≤ (ell D : ℤ))
    (hlarge : γ ^ 2 + 3 * γ + 1 < p ^ e) {P₀ : Place E K} (hP₀ : P₀.deg = 1)
    (T : Finset (Place E K)) (hT : ∀ P ∈ T, P.deg ∣ r) :
    ∑ P ∈ T, P.deg ≤ Fintype.card E ^ r + (2 * γ + 1) * p ^ e := by
  classical
  set q₀ := p ^ e with hq₀_def
  have hq₀ : 1 ≤ q₀ := by omega
  have hqq : Fintype.card E ^ r = q₀ * q₀ := by rw [hQ, hq₀_def, ← pow_add, two_mul]
  have hdim := bombieri_ell_lt hK hR hP₀ hlarge
  have hsep : (q₀ - 1) * q₀ < Fintype.card E ^ r := by
    rw [hqq]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  obtain ⟨s, t, x, y, hx, hy, hrel, hf0⟩ :=
    exists_bombieri_auxiliary_pow hK P₀ hP₀ (q₀ - 1) (q₀ + 2 * γ) q₀ r (by omega) hsep hdim
  have hcount := bombieri_count_deg_dvd hK hQ hP₀ (q₀ - 1) (q₀ + 2 * γ) Finset.univ x y
    (fun i _ => hx i) (fun i _ => hy i) hrel hf0 (T.erase P₀)
    (fun P hP => hT P (Finset.mem_of_mem_erase hP)) (Finset.notMem_erase P₀ T)
  have hc : q₀ * ∑ P ∈ T.erase P₀, P.deg ≤ q₀ * ((q₀ - 1) + q₀ * (q₀ + 2 * γ)) := by
    rw [mul_add, ← mul_assoc, ← hqq]
    exact_mod_cast hcount
  have hc' := Nat.le_of_mul_le_mul_left hc (by omega)
  have hT' : ∑ P ∈ T, P.deg ≤ ∑ P ∈ T.erase P₀, P.deg + 1 := by
    by_cases hP₀T : P₀ ∈ T
    · rw [← Finset.add_sum_erase T _ hP₀T, hP₀, add_comm]
    · rw [Finset.erase_eq_of_notMem hP₀T]
      omega
  calc ∑ P ∈ T, P.deg ≤ (q₀ - 1) + q₀ * (q₀ + 2 * γ) + 1 := by omega
    _ = Fintype.card E ^ r + (2 * γ + 1) * q₀ := by
      rw [hqq]
      zify [hq₀]
      ring

/-- **Bombieri's estimate for `N_r`.** Under the hypotheses of `bombieri_bound_deg_dvd'`, the
places of degree dividing `r` form a finite set, and the sum of their degrees (the number of
degree-one places of the constant field extension of degree `r`) is at most
`q ^ r + (2γ + 1) q₀`. -/
theorem sum_deg_places_deg_dvd_le_bombieri (hK : IsFunctionField E K) [Fintype E] {p e r : ℕ}
    [Fact p.Prime] [CharP E p] (hQ : Fintype.card E ^ r = p ^ (2 * e)) (γ : ℕ)
    (hR : ∀ D : Divisor E K, divisorDeg D + 1 - (γ : ℤ) ≤ (ell D : ℤ))
    (hlarge : γ ^ 2 + 3 * γ + 1 < p ^ e) {P₀ : Place E K} (hP₀ : P₀.deg = 1) :
    ∃ h : {P : Place E K | P.deg ∣ r}.Finite,
      ∑ P ∈ h.toFinset, P.deg ≤ Fintype.card E ^ r + (2 * γ + 1) * p ^ e := by
  have hr : 0 < r := by
    refine Nat.pos_of_ne_zero ?_
    rintro rfl
    rw [pow_zero, eq_comm, Nat.pow_eq_one] at hQ
    obtain rfl : e = 0 := by simpa [(Fact.out : p.Prime).one_lt.ne'] using hQ
    simp at hlarge
  have hfin := finite_places_deg_dvd hK hr
  exact ⟨hfin, bombieri_bound_deg_dvd' hK hQ γ hR hlarge hP₀ _
    fun P hP => hfin.mem_toFinset.mp hP⟩

end MaximalLinearCombinations.Weil
