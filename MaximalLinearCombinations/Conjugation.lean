module

public import MaximalLinearCombinations.HomogeneousFactor
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.Nilpotent
public import Mathlib.Data.Int.GCD
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Conjugating polynomials by a field automorphism

Let `K` be an extension of a field `k` and `τ` an automorphism of `K` over `k`.  Applying `τ` to
every coefficient gives an automorphism `polyConj τ` of the polynomial ring over `K`, which fixes
every polynomial with coefficients in `k`.

Instead of describing the full factorisation over the algebraic closure of a form over `k` into
conjugate factors, we prove the two facts about conjugate factors that the constructions need:

* `exists_pow_polyConj_associated`: if `G` is an irreducible factor over `K` of a polynomial `F`
  with coefficients in `k`, then some conjugate `τ ^ r` of `G` with
  `r * deg G ≤ deg F` is again `G` up to a unit.
* `eval_polyConj_pow_eq_zero`: if moreover `P` is a point fixed by `τ ^ n` with `n` coprime to
  `r`, and `G` vanishes at `P`, then every conjugate of `G` vanishes at `P`.
-/

@[expose] public section

open MvPolynomial

namespace MaximalLinearCombinations

variable {k : Type*} [Field k] {K : Type*} [Field K] [Algebra k K] {ι : Type*}

/-- Apply a field automorphism to every coefficient of a polynomial. -/
noncomputable def polyConj (τ : K ≃ₐ[k] K) : MvPolynomial ι K ≃ₐ[k] MvPolynomial ι K :=
  mapAlgEquiv ι τ

theorem polyConj_apply (τ : K ≃ₐ[k] K) (G : MvPolynomial ι K) :
    polyConj τ G = map (τ : K →+* K) G :=
  rfl

theorem coeff_polyConj (τ : K ≃ₐ[k] K) (G : MvPolynomial ι K) (m : ι →₀ ℕ) :
    (polyConj τ G).coeff m = τ (G.coeff m) := by
  rw [polyConj_apply, coeff_map]
  rfl

theorem polyConj_C (τ : K ≃ₐ[k] K) (a : K) : polyConj τ (C a : MvPolynomial ι K) = C (τ a) := by
  rw [polyConj_apply, map_C]
  rfl

theorem polyConj_X (τ : K ≃ₐ[k] K) (i : ι) : polyConj τ (X i : MvPolynomial ι K) = X i := by
  rw [polyConj_apply, map_X]

/-- Conjugation fixes polynomials with coefficients in the base field. -/
theorem polyConj_map_algebraMap (τ : K ≃ₐ[k] K) (F : MvPolynomial ι k) :
    polyConj τ (map (algebraMap k K) F) = map (algebraMap k K) F := by
  ext m
  rw [coeff_polyConj, coeff_map, AlgEquiv.commutes]

theorem polyConj_mul (τ τ' : K ≃ₐ[k] K) (G : MvPolynomial ι K) :
    polyConj (τ * τ') G = polyConj τ (polyConj τ' G) := by
  ext m
  simp only [coeff_polyConj, AlgEquiv.mul_apply]

theorem polyConj_one (G : MvPolynomial ι K) : polyConj (1 : K ≃ₐ[k] K) G = G := by
  ext m
  simp only [coeff_polyConj, AlgEquiv.one_apply]

/-- Conjugating a polynomial and its argument conjugates the value. -/
theorem eval_polyConj (τ : K ≃ₐ[k] K) (P : ι → K) (G : MvPolynomial ι K) :
    eval (fun i => τ (P i)) (polyConj τ G) = τ (eval P G) := by
  induction G using MvPolynomial.induction_on with
  | C a => rw [polyConj_C, eval_C, eval_C]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq, map_add]
  | mul_X p i hp => rw [map_mul, map_mul, map_mul, hp, polyConj_X, eval_X, eval_X, map_mul]

theorem totalDegree_polyConj (τ : K ≃ₐ[k] K) (G : MvPolynomial ι K) :
    (polyConj τ G).totalDegree = G.totalDegree := by
  rw [polyConj_apply, totalDegree, totalDegree, support_map_of_injective _ τ.injective]

theorem isHomogeneous_polyConj (τ : K ≃ₐ[k] K) {G : MvPolynomial ι K} {e : ℕ}
    (hG : G.IsHomogeneous e) : (polyConj τ G).IsHomogeneous e :=
  hG.map _

theorem irreducible_polyConj (τ : K ≃ₐ[k] K) {G : MvPolynomial ι K} (hG : Irreducible G) :
    Irreducible (polyConj τ G) :=
  (MulEquiv.irreducible_iff (polyConj τ)).mpr hG

theorem associated_polyConj (τ : K ≃ₐ[k] K) {G H : MvPolynomial ι K} (h : Associated G H) :
    Associated (polyConj τ G) (polyConj τ H) := by
  obtain ⟨u, rfl⟩ := h
  rw [map_mul]
  exact associated_mul_unit_right _ _ (u.isUnit.map (polyConj τ))

/-- Associated polynomials vanish at the same points. -/
theorem eval_eq_zero_iff_of_associated {G H : MvPolynomial ι K} (h : Associated G H)
    (P : ι → K) : eval P G = 0 ↔ eval P H = 0 := by
  obtain ⟨u, rfl⟩ := h
  have hu : IsUnit (eval P (u : MvPolynomial ι K)) := u.isUnit.map (eval P)
  rw [map_mul, mul_eq_zero, or_iff_left hu.ne_zero]

/-- Over a domain, the total degree of a product of nonzero polynomials is the sum of the total
degrees. -/
theorem totalDegree_prod_of_ne_zero {R α : Type*} [CommRing R] [IsDomain R] (s : Finset α)
    (f : α → MvPolynomial ι R) (h : ∀ i ∈ s, f i ≠ 0) :
    (∏ i ∈ s, f i).totalDegree = ∑ i ∈ s, (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, f i ≠ 0 := fun i hi => h i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      totalDegree_mul_of_isDomain (h a (Finset.mem_insert_self a s))
        (Finset.prod_ne_zero_iff.mpr hs), ih hs]

/-- A nonzero polynomial over a field that is not a unit has positive total degree. -/
theorem totalDegree_pos_of_not_isUnit {A : MvPolynomial ι K} (hA0 : A ≠ 0) (hA : ¬IsUnit A) :
    0 < A.totalDegree := by
  by_contra h
  have h0 : A.totalDegree = 0 := by omega
  refine hA (isUnit_iff_totalDegree_of_isReduced.mpr ⟨?_, h0⟩)
  refine isUnit_iff_ne_zero.mpr fun hc => hA0 ?_
  rw [totalDegree_eq_zero_iff_eq_C.mp h0, hc, C_0]

/-- An irreducible polynomial over a field has positive total degree. -/
theorem totalDegree_pos_of_irreducible {G : MvPolynomial ι K} (hG : Irreducible G) :
    0 < G.totalDegree :=
  totalDegree_pos_of_not_isUnit hG.ne_zero hG.not_isUnit

/-- **Period bound.** Let `G` be an irreducible factor over `K` of a nonzero polynomial `F` with
coefficients in `k`, and `τ` an automorphism of `K` over `k`.  Then `τ ^ r` fixes `G` up to a
unit for some `r ≥ 1` with `r * deg G ≤ deg F`: otherwise `F` would be divisible by more pairwise
distinct conjugates of `G` than its degree allows. -/
theorem exists_pow_polyConj_associated {F : MvPolynomial ι k} (hF : F ≠ 0)
    {G : MvPolynomial ι K} (hG : Irreducible G) (hGF : G ∣ map (algebraMap k K) F)
    (τ : K ≃ₐ[k] K) :
    ∃ r, 0 < r ∧ r * G.totalDegree ≤ F.totalDegree ∧ Associated (polyConj (τ ^ r) G) G := by
  classical
  have hFK0 : map (algebraMap k K) F ≠ 0 :=
    (map_ne_zero_iff _ (map_injective _ (algebraMap k K).injective)).mpr hF
  have hFKdeg : (map (algebraMap k K) F).totalDegree = F.totalDegree := by
    rw [totalDegree, totalDegree, support_map_of_injective _ (algebraMap k K).injective]
  have hg : 0 < G.totalDegree := totalDegree_pos_of_irreducible hG
  by_contra hcon
  push Not at hcon
  have hirr : ∀ i, Irreducible (polyConj (τ ^ i) G) := fun i => irreducible_polyConj _ hG
  have hdvd : ∀ i, polyConj (τ ^ i) G ∣ map (algebraMap k K) F := fun i => by
    have h := map_dvd (polyConj (ι := ι) (τ ^ i)) hGF
    rwa [polyConj_map_algebraMap] at h
  have key : ∀ i j, i < j → j ≤ F.totalDegree / G.totalDegree →
      IsRelPrime (polyConj (τ ^ i) G) (polyConj (τ ^ j) G) := by
    intro i j hij hj
    rw [(hirr i).isRelPrime_iff_not_dvd]
    intro hd
    have hass : Associated (polyConj (τ ^ i) G) (polyConj (τ ^ j) G) :=
      (hirr i).associated_of_dvd (hirr j) hd
    have hass' := associated_polyConj (ι := ι) (τ ^ i)⁻¹ hass
    rw [← polyConj_mul, ← polyConj_mul, inv_mul_cancel, polyConj_one,
      show j = i + (j - i) by omega, pow_add, inv_mul_cancel_left] at hass'
    refine hcon (j - i) (by omega) ?_ hass'.symm
    calc (j - i) * G.totalDegree ≤ F.totalDegree / G.totalDegree * G.totalDegree :=
          Nat.mul_le_mul_right _ (by omega)
      _ ≤ F.totalDegree := Nat.div_mul_le_self _ _
  have hpair : (↑(Finset.range (F.totalDegree / G.totalDegree + 1)) : Set ℕ).Pairwise
      (Function.onFun IsRelPrime fun i => polyConj (τ ^ i) G) := by
    intro i hi j hj hij
    rw [Finset.coe_range, Set.mem_Iio] at hi hj
    rcases lt_or_gt_of_ne hij with h | h
    · exact key i j h (by omega)
    · exact (key j i h (by omega)).symm
  have hprod := Finset.prod_dvd_of_isRelPrime hpair fun i _ => hdvd i
  have hdeg := totalDegree_le_of_dvd_of_isDomain hprod hFK0
  rw [totalDegree_prod_of_ne_zero _ _ fun i _ => (hirr i).ne_zero, hFKdeg] at hdeg
  simp only [totalDegree_polyConj, Finset.sum_const, Finset.card_range, smul_eq_mul] at hdeg
  have := Nat.lt_mul_div_succ F.totalDegree hg
  rw [mul_comm] at this
  omega

/-- If `r ≥ 1` is coprime to `n`, then some multiple of `r` is one more than a multiple of
`n`. -/
theorem exists_mul_eq_one_add_mul {r n : ℕ} (hr : 0 < r) (h : Nat.Coprime r n) :
    ∃ a b, r * a = 1 + n * b := by
  rcases Nat.lt_or_ge 1 n with hn | hn
  · obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime h hn
    exact ⟨m, r * m / n, by rw [← hm, add_comm, Nat.div_add_mod]⟩
  · obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
    · rw [Nat.coprime_zero_right] at h
      exact ⟨1, 0, by omega⟩
    · exact ⟨1, r - 1, by omega⟩

/-- **Vanishing of conjugates.** Suppose `τ ^ r` fixes the polynomial `G` up to a unit, `τ ^ n`
fixes the point `P`, and `r ≥ 1` is coprime to `n`.  If `G` vanishes at `P`, then so does every
conjugate of `G`.  Equivalently, `G` vanishes at every conjugate of `P`. -/
theorem eval_polyConj_pow_eq_zero {G : MvPolynomial ι K} {τ : K ≃ₐ[k] K} {r n : ℕ}
    (hr0 : 0 < r) (hr : Associated (polyConj (τ ^ r) G) G) {P : ι → K}
    (hP : ∀ i, (τ ^ n) (P i) = P i) (hcop : Nat.Coprime r n) (h : eval P G = 0) (j : ℕ) :
    eval P (polyConj (τ ^ j) G) = 0 := by
  have hup : ∀ a, eval P (polyConj (τ ^ (a * r)) G) = 0 := by
    intro a
    induction a with
    | zero => rwa [Nat.zero_mul, pow_zero, polyConj_one]
    | succ a ih =>
      rw [Nat.succ_mul, pow_add, polyConj_mul]
      exact (eval_eq_zero_iff_of_associated (associated_polyConj _ hr) P).mpr ih
  have hdown : ∀ s j, eval P (polyConj (τ ^ (j + n * s)) G) = 0 →
      eval P (polyConj (τ ^ j) G) = 0 := by
    intro s
    induction s with
    | zero => intro j hj; rwa [Nat.mul_zero, Nat.add_zero] at hj
    | succ s ih =>
      intro j hj
      apply ih
      have h1 : j + n * (s + 1) = n + (j + n * s) := by ring
      rw [h1, pow_add, polyConj_mul] at hj
      have h2 := eval_polyConj (τ ^ n) P (polyConj (τ ^ (j + n * s)) G)
      simp only [hP] at h2
      rw [h2] at hj
      exact (map_eq_zero _).mp hj
  obtain ⟨a, b, hab⟩ := exists_mul_eq_one_add_mul hr0 hcop
  apply hdown (b * j) j
  have h3 : j + n * (b * j) = j * a * r := by
    rw [show j * a * r = r * a * j by ring, hab]
    ring
  rw [h3]
  exact hup _

end MaximalLinearCombinations
