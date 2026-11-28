module

public import MaximalLinearCombinations.Weil.Smooth.LogDerivative
public import Mathlib.Algebra.Order.Antidiag.Finsupp
public import Mathlib.Data.Set.Card
public import Mathlib.NumberTheory.Divisors

/-!
# The coefficients of the zeta function

Let `X` be a set of "places", each with a positive degree `deg x`, with finitely many places of
each degree.  An *effective divisor* is a finitely supported `D : Pl →₀ ℤ` with `D ≥ 0`; its degree
is `∑ D(x) deg x`.  Write

* `effCount deg n` for the number `A_n` of effective divisors of degree `n`;
* `placeSum deg k = ∑_{d ∣ k} d B_d`, where `B_d` is the number of places of degree `d`.

For a function field over `𝔽_q`, `placeSum deg k` is the number `N_k` of places of degree one of the
constant field extension of degree `k`.  The zeta function `Z(t) = ∑ A_n tⁿ` is the Euler product
`∏_x (1 - t ^ deg x)⁻¹`, so its logarithmic derivative is `t Z'(t) / Z(t) = ∑_{k ≥ 1} N_k tᵏ`.
In terms of coefficients (`effCount_mul_eq_sum`):

  `n A_n = ∑_{k = 1}^n N_k A_{n - k}`.

With the logarithmic derivative of a product of linear factors (`LogDerivative.lean`), this turns
the rationality `Z(t) (1 - t) (1 - q t) = ∏ᵢ (1 - αᵢ t)` into `N_k = q ^ k + 1 - ∑ᵢ αᵢ ᵏ`
(`placeSum_eq_of_zeta_mul_eq_prod`; Stichtenoth, *Algebraic Function Fields and Codes*,
Corollary 5.1.16).

The proof truncates the Euler product to a finite set `S` of places containing those of degree at
most `n`: the coefficient of `tⁿ` in `∏_{x ∈ S} (1 - t ^ deg x)⁻¹` counts the effective divisors of
degree `n` supported on `S`, which are all of them.
-/

@[expose] public section

open PowerSeries

namespace MaximalLinearCombinations.Weil

variable {Pl : Type*} (deg : Pl → ℕ)

/-- The effective divisors of degree `n`, for the degree function `deg`. -/
def effDivisors (n : ℕ) : Set (Pl →₀ ℤ) :=
  {D | 0 ≤ D ∧ D.sum (fun x k => k * (deg x : ℤ)) = n}

/-- The number `A_n` of effective divisors of degree `n`. -/
noncomputable def effCount (n : ℕ) : ℕ :=
  (effDivisors deg n).ncard

/-- `∑_{d ∣ k} d B_d`, where `B_d` is the number of places of degree `d`. -/
noncomputable def placeSum (k : ℕ) : ℕ :=
  ∑ d ∈ k.divisors, d * {x | deg x = d}.ncard

/-! ### The Euler factor `(1 - t ^ d)⁻¹ = ∑_j t ^ (j d)` -/

/-- The power series `∑_j t ^ (j d)`. -/
noncomputable def geomSeries (d : ℕ) : ℤ⟦X⟧ :=
  mk fun n => if d ∣ n then 1 else 0

theorem coeff_geomSeries (d n : ℕ) : coeff n (geomSeries d) = if d ∣ n then 1 else 0 := by
  simp [geomSeries]

theorem one_sub_X_pow_mul_geomSeries {d : ℕ} (hd : 0 < d) :
    (1 - X ^ d) * geomSeries d = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, coeff_X_pow_mul', coeff_geomSeries, coeff_one]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Nat.not_le.mpr hd]
  · rw [ite_eq_right hn.ne']
    by_cases h1 : d ≤ n
    · simp [h1, coeff_geomSeries, Nat.dvd_sub_iff_left h1 dvd_rfl]
    · have : ¬ d ∣ n := fun h => h1 (Nat.le_of_dvd hn h)
      simp [h1, this]

theorem eulerOp_X_pow {d : ℕ} (hd : 0 < d) : eulerOp (X ^ d : ℤ⟦X⟧) = C (d : ℤ) * X ^ d := by
  rw [eulerOp, derivative_X_pow, ← mul_assoc, mul_comm X, mul_assoc, ← pow_succ',
    Nat.sub_add_cancel hd]

/-- The logarithmic derivative of `∑_j t ^ (j d)` is `d t ^ d ∑_j t ^ (j d)`. -/
theorem eulerOp_geomSeries {d : ℕ} (hd : 0 < d) :
    eulerOp (geomSeries d) = geomSeries d * (C (d : ℤ) * X ^ d * geomSeries d) := by
  have h1 := one_sub_X_pow_mul_geomSeries hd
  have h2 := congrArg eulerOp h1
  rw [eulerOp_mul] at h2
  have h0 : eulerOp (1 : ℤ⟦X⟧) = 0 := by simp [eulerOp]
  have h3 : eulerOp (1 - X ^ d : ℤ⟦X⟧) = -(C (d : ℤ) * X ^ d) := by
    rw [eulerOp, map_sub, mul_sub, ← eulerOp, ← eulerOp, eulerOp_X_pow hd]
    simp [eulerOp]
  rw [h0, h3] at h2
  calc eulerOp (geomSeries d) = geomSeries d * ((1 - X ^ d) * eulerOp (geomSeries d)) := by
        rw [← mul_assoc, mul_comm (geomSeries d), h1, one_mul]
    _ = _ := by
        congr 1
        linear_combination h2

theorem coeff_logGeom {d : ℕ} (hd : 0 < d) (k : ℕ) :
    coeff k (C (d : ℤ) * X ^ d * geomSeries d) = if d ∣ k ∧ 0 < k then (d : ℤ) else 0 := by
  rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  split_ifs with h1 h2 h2
  · rw [coeff_geomSeries, ite_eq_left ((Nat.dvd_sub_iff_left h1 dvd_rfl).mpr h2.1), mul_one]
  · rw [coeff_geomSeries, ite_eq_right, mul_zero]
    intro h
    exact h2 ⟨(Nat.dvd_sub_iff_left h1 dvd_rfl).mp h, hd.trans_le h1⟩
  · exact absurd (Nat.le_of_dvd h2.2 h2.1) h1
  · simp

/-! ### The truncated zeta function -/

/-- The Euler product over a finite set `S` of places. -/
noncomputable def zetaOn (S : Finset Pl) : ℤ⟦X⟧ :=
  ∏ x ∈ S, geomSeries (deg x)

/-- Its logarithmic derivative `∑_{x ∈ S} deg x · t ^ deg x / (1 - t ^ deg x)`. -/
noncomputable def logZetaOn (S : Finset Pl) : ℤ⟦X⟧ :=
  ∑ x ∈ S, C (deg x : ℤ) * X ^ deg x * geomSeries (deg x)

variable {deg}

theorem eulerOp_zetaOn (hpos : ∀ x, 0 < deg x) (S : Finset Pl) :
    eulerOp (zetaOn deg S) = zetaOn deg S * logZetaOn deg S := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [zetaOn, logZetaOn, eulerOp]
  | insert y S hy ih =>
    rw [zetaOn, logZetaOn, Finset.prod_insert hy, Finset.sum_insert hy]
    exact eulerOp_mul_of_eq (eulerOp_geomSeries (hpos y)) ih

theorem coeff_logZetaOn (hpos : ∀ x, 0 < deg x) (S : Finset Pl) {k : ℕ} (hk : 0 < k)
    (hS : ∀ x, deg x ∣ k → x ∈ S) :
    coeff k (logZetaOn deg S) = placeSum deg k := by
  classical
  rw [logZetaOn, map_sum]
  simp_rw [coeff_logGeom (hpos _), and_iff_left hk]
  rw [← Finset.sum_filter, placeSum, Nat.cast_sum]
  rw [← Finset.sum_fiberwise_of_maps_to (g := deg) (t := k.divisors)
    (fun x hx => Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hx).2, hk.ne'⟩)]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdk := Nat.dvd_of_mem_divisors hd
  have hset : {x | deg x = d} = ↑((S.filter fun x => deg x ∣ k).filter fun x => deg x = d) := by
    ext x
    simp only [Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_filter]
    constructor
    · rintro rfl
      exact ⟨⟨hS x hdk, hdk⟩, rfl⟩
    · exact fun h => h.2
  rw [hset, Set.ncard_coe_finset, Finset.sum_congr rfl fun x hx => by
    rw [(Finset.mem_filter.mp hx).2], Finset.sum_const, nsmul_eq_mul]
  push_cast
  ring

variable (deg) in
/-- The divisor `D` seen as the function `x ↦ D(x) deg x` with values in `ℕ`. -/
noncomputable def weighted (D : Pl →₀ ℤ) : Pl →₀ ℕ :=
  Finsupp.onFinset D.support (fun x => (D x).toNat * deg x) fun x hx => by
    rw [Finsupp.mem_support_iff]
    rintro h
    simp [h] at hx

theorem weighted_apply (D : Pl →₀ ℤ) (x : Pl) : weighted deg D x = (D x).toNat * deg x := rfl

theorem support_subset_of_mem_effDivisors {n : ℕ} {D : Pl →₀ ℤ} (hD : D ∈ effDivisors deg n)
    {x : Pl} (hx : x ∈ D.support) : deg x ≤ n := by
  classical
  obtain ⟨hD0, hdeg⟩ := hD
  have hle : D x * (deg x : ℤ) ≤ D.sum (fun x k => k * (deg x : ℤ)) := by
    rw [Finsupp.sum]
    exact Finset.single_le_sum (f := fun x => D x * (deg x : ℤ))
      (fun y _ => mul_nonneg (hD0 y) (Int.natCast_nonneg _)) hx
  have h1 : 1 ≤ D x := by
    have := hD0 x
    have := Finsupp.mem_support_iff.mp hx
    simp only [Finsupp.coe_zero, Pi.zero_apply] at *
    omega
  have : (deg x : ℤ) ≤ n := by
    rw [hdeg] at hle
    nlinarith [Int.natCast_nonneg (deg x)]
  exact_mod_cast this

/-- The truncated count: for `S` containing every place of degree at most `n`, the coefficient of
`tⁿ` in the Euler product over `S` is the number of effective divisors of degree `n`. -/
theorem coeff_zetaOn (hpos : ∀ x, 0 < deg x) (S : Finset Pl) {n : ℕ}
    (hS : ∀ x, deg x ≤ n → x ∈ S) :
    coeff n (zetaOn deg S) = effCount deg n ∧ (effDivisors deg n).Finite := by
  classical
  set T := (S.finsuppAntidiag n).filter fun l : Pl →₀ ℕ => ∀ i ∈ S, deg i ∣ l i
  have hcoeff : coeff n (zetaOn deg S) = T.card := by
    rw [zetaOn, coeff_prod]
    simp_rw [coeff_geomSeries, Finset.prod_boole]
    rw [Finset.sum_boole]
  have hsupp : ∀ D ∈ effDivisors deg n, D.support ⊆ S := fun D hD x hx =>
    hS x (support_subset_of_mem_effDivisors hD hx)
  have hsum : ∀ D ∈ effDivisors deg n, ∑ x ∈ S, D x * (deg x : ℤ) = n := by
    intro D hD
    rw [← hD.2, Finsupp.sum_of_support_subset D (hsupp D hD) _ fun _ _ => by simp]
  have hmaps : ∀ D (hD : D ∈ effDivisors deg n), weighted deg D ∈ T := by
    intro D hD
    simp only [T, Finset.mem_filter, Finset.mem_finsuppAntidiag, weighted_apply]
    refine ⟨⟨?_, fun x hx => hsupp D hD ?_⟩, fun i _ => dvd_mul_left _ _⟩
    · have := hsum D hD
      have h2 : ∑ x ∈ S, ((D x).toNat * deg x : ℕ) = (∑ x ∈ S, D x * (deg x : ℤ)) := by
        push_cast
        exact Finset.sum_congr rfl fun x _ => by rw [Int.toNat_of_nonneg (hD.1 x)]
      exact_mod_cast h2.trans this
    · rw [Finsupp.mem_support_iff] at hx ⊢
      rintro h
      exact hx (by simp [weighted_apply, h])
  have hinj : ∀ D₁ (h₁ : D₁ ∈ effDivisors deg n) D₂ (h₂ : D₂ ∈ effDivisors deg n),
      weighted deg D₁ = weighted deg D₂ → D₁ = D₂ := by
    intro D₁ h₁ D₂ h₂ h
    ext x
    have hx := congrArg (· x) h
    simp only [weighted_apply] at hx
    have := Nat.eq_of_mul_eq_mul_right (hpos x) hx
    rw [← Int.toNat_of_nonneg (h₁.1 x), ← Int.toNat_of_nonneg (h₂.1 x), this]
  have hsurj : ∀ l ∈ T, ∃ D, ∃ hD : D ∈ effDivisors deg n, weighted deg D = l := by
    intro l hl
    simp only [T, Finset.mem_filter, Finset.mem_finsuppAntidiag] at hl
    obtain ⟨⟨hlsum, hlsupp⟩, hldvd⟩ := hl
    have hdiv : ∀ x, (l x / deg x) * deg x = l x := by
      intro x
      by_cases hx : x ∈ S
      · exact Nat.div_mul_cancel (hldvd x hx)
      · have : l x = 0 := Finsupp.notMem_support_iff.mp fun h => hx (hlsupp h)
        simp [this]
    let D : Pl →₀ ℤ := Finsupp.onFinset l.support (fun x => ((l x / deg x : ℕ) : ℤ)) fun x hx => by
      rw [Finsupp.mem_support_iff]
      rintro h
      simp [h] at hx
    have hDapp : ∀ x, D x = ((l x / deg x : ℕ) : ℤ) := fun x => rfl
    have hDsupp : D.support ⊆ S := fun x hx => hlsupp (Finsupp.support_onFinset_subset hx)
    refine ⟨D, ⟨fun x => by simp only [hDapp, Finsupp.coe_zero, Pi.zero_apply]; positivity, ?_⟩, ?_⟩
    · rw [Finsupp.sum_of_support_subset D hDsupp _ fun _ _ => by simp, ← hlsum]
      push_cast
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hDapp]
      exact_mod_cast hdiv x
    · ext x
      rw [weighted_apply, hDapp, Int.toNat_natCast, hdiv]
  have hcard : (effDivisors deg n).ncard = (T : Set (Pl →₀ ℕ)).ncard :=
    Set.ncard_congr (fun D _ => weighted deg D) hmaps (fun a b ha hb => hinj a ha b hb) hsurj
  refine ⟨by rw [hcoeff, effCount, hcard, Set.ncard_coe_finset], ?_⟩
  refine Set.Finite.of_finite_image (f := weighted deg) (T.finite_toSet.subset ?_)
    fun a ha b hb => hinj a ha b hb
  rintro _ ⟨D, hD, rfl⟩
  exact hmaps D hD

/-! ### The coefficient identity -/

theorem finite_deg_le (hfin : ∀ d, {x | deg x = d}.Finite) (n : ℕ) :
    {x | deg x ≤ n}.Finite := by
  have : {x | deg x ≤ n} = ⋃ d ∈ Set.Iic n, {x | deg x = d} := by
    ext x
    simp
  rw [this]
  exact (Set.finite_Iic n).biUnion fun d _ => hfin d

/-- **The logarithmic derivative of the zeta function**, in terms of coefficients:
`n A_n = ∑_{k = 0}^n N_k A_{n - k}` (the term `k = 0` vanishes, since `N_0 = 0`). -/
theorem effCount_mul_eq_sum (hpos : ∀ x, 0 < deg x) (hfin : ∀ d, {x | deg x = d}.Finite)
    (n : ℕ) :
    n * effCount deg n = ∑ k ∈ Finset.range (n + 1), placeSum deg k * effCount deg (n - k) := by
  set S := (finite_deg_le hfin n).toFinset
  have hS : ∀ m ≤ n, ∀ x, deg x ≤ m → x ∈ S := fun m hm x hx => by simpa [S] using hx.trans hm
  have h := congrArg (coeff n) (eulerOp_zetaOn hpos S)
  rw [coeff_eulerOp, mul_comm (zetaOn deg S), coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => coeff i (logZetaOn deg S) * coeff j (zetaOn deg S)),
    (coeff_zetaOn hpos S (hS n le_rfl)).1] at h
  have h' : ((n * effCount deg n : ℕ) : ℤ) =
      ((∑ k ∈ Finset.range (n + 1), placeSum deg k * effCount deg (n - k) : ℕ) : ℤ) := by
    push_cast
    rw [h]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [(coeff_zetaOn hpos S (hS (n - k) (Nat.sub_le n k))).1]
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · have h0 : coeff 0 (logZetaOn deg S) = 0 := by
        rw [logZetaOn, map_sum]
        exact Finset.sum_eq_zero fun x _ => by rw [coeff_logGeom (hpos x)]; simp
      simp [h0, placeSum]
    · rw [coeff_logZetaOn hpos S hk0 fun x hx => hS k hkn x (Nat.le_of_dvd hk0 hx)]
  exact_mod_cast h'

/-! ### The zeta function as a power series -/

variable (deg) in
/-- The zeta function `Z(t) = ∑ A_n tⁿ`, with coefficients in any commutative ring. -/
noncomputable def zetaSeries (R : Type*) [CommRing R] : R⟦X⟧ :=
  mk fun n => (effCount deg n : R)

variable (deg) in
/-- The series `∑_k N_k tᵏ`. -/
noncomputable def placeSeries (R : Type*) [CommRing R] : R⟦X⟧ :=
  mk fun k => (placeSum deg k : R)

/-- The zeta function satisfies `t Z'(t) = Z(t) ∑_k N_k tᵏ`. -/
theorem eulerOp_zetaSeries (hpos : ∀ x, 0 < deg x) (hfin : ∀ d, {x | deg x = d}.Finite)
    (R : Type*) [CommRing R] :
    eulerOp (zetaSeries deg R) = zetaSeries deg R * placeSeries deg R := by
  ext n
  rw [coeff_eulerOp, mul_comm (zetaSeries deg R), coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => coeff i (placeSeries deg R) * coeff j (zetaSeries deg R))]
  simp only [zetaSeries, placeSeries, coeff_mk]
  have h := congrArg (Nat.cast : ℕ → R) (effCount_mul_eq_sum hpos hfin n)
  push_cast at h
  linear_combination h

/-- **The number of places of degree one over `𝔽_{q^k}` from the zeta function.**  If
`Z(t) (1 - t) (1 - q t) = ∏ᵢ (1 - αᵢ t)` over an integral domain, then
`N_k = q ^ k + 1 - ∑ᵢ αᵢ ᵏ` for every `k ≥ 1`. -/
theorem placeSum_eq_of_zeta_mul_eq_prod (hpos : ∀ x, 0 < deg x)
    (hfin : ∀ d, {x | deg x = d}.Finite) {R : Type*} [CommRing R] [IsDomain R] (q : R)
    {ι : Type*} (s : Finset ι) (α : ι → R)
    (h : zetaSeries deg R * ((1 - X) * (1 - C q * X)) = ∏ i ∈ s, (1 - C (α i) * X))
    {k : ℕ} (hk : k ≠ 0) :
    (placeSum deg k : R) = q ^ k + 1 - ∑ i ∈ s, α i ^ k := by
  have h' : zetaSeries deg R * ∏ j : Fin 2, (1 - C (![1, q] j) * X) =
      ∏ i ∈ s, (1 - C (α i) * X) := by
    simpa [Fin.prod_univ_two] using h
  have := coeff_logDeriv_of_mul_prod_eq_prod s α Finset.univ ![1, q]
    (eulerOp_zetaSeries hpos hfin R) h' hk
  simp only [placeSeries, coeff_mk, Fin.sum_univ_two] at this
  rw [this]
  simp
  ring

variable (deg) in
/-- `∑_{d ∣ k} d B_d` is the sum of the degrees of the places of degree dividing `k`. -/
theorem placeSum_eq_sum_deg_dvd {k : ℕ} (hk : k ≠ 0) (h : {x | deg x ∣ k}.Finite) :
    placeSum deg k = ∑ x ∈ h.toFinset, deg x := by
  classical
  rw [placeSum, ← Finset.sum_fiberwise_of_maps_to (g := deg) (t := k.divisors)
    (fun x hx => Nat.mem_divisors.mpr ⟨by simpa using hx, hk⟩)]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdk := Nat.dvd_of_mem_divisors hd
  have hset : {x | deg x = d} = ↑(h.toFinset.filter fun x => deg x = d) := by
    ext x
    simp only [Set.mem_ofPred_eq, Finset.coe_filter, Set.Finite.mem_toFinset]
    constructor
    · rintro rfl
      exact ⟨hdk, rfl⟩
    · exact fun h => h.2
  rw [hset, Set.ncard_coe_finset, Finset.sum_congr rfl fun x hx => by
    rw [(Finset.mem_filter.mp hx).2], Finset.sum_const, smul_eq_mul, mul_comm]

end MaximalLinearCombinations.Weil
