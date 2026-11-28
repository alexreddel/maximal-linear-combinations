module

public import MaximalLinearCombinations.Weil.Smooth.Adeles
public import Mathlib.Data.Finsupp.Order

/-!
# The index of speciality and the first form of Riemann–Roch

Suppose Riemann's inequality `ℓ(D) ≥ deg D + 1 - γ` holds for every divisor, for some `γ`.  The
least such `γ` is the genus `g` (`genusOf`).  We prove (Stichtenoth, Theorem 1.5.4) that for every
divisor `A` the index of speciality

  `i(A) = dim 𝔸 / (𝔸(A) + K)`

is finite and `ℓ(A) - i(A) = deg A + 1 - g`.

The key count (Stichtenoth, Lemma 1.5.3) is that for `A ≤ B` the image of `𝔸(B)` in
`𝔸 / (𝔸(A) + K)` has dimension `(deg B - ℓ(B)) - (deg A - ℓ(A))`.  For `B` large this image is
everything: `𝔸 = 𝔸(B) + K` as soon as `ℓ(B) = deg B + 1 - g`.
-/

@[expose] public section

namespace MaximalLinearCombinations.Weil

variable {E K : Type*} [Field E] [Field K] [Algebra E K]

variable (E K) in
/-- Riemann's inequality with parameter `γ`. -/
def RiemannBound (γ : ℕ) : Prop :=
  ∀ D : Divisor E K, divisorDeg D + 1 - (γ : ℤ) ≤ ell D

open Classical in
/-- The genus: the least `γ` for which Riemann's inequality holds. -/
noncomputable def genusOf (h : ∃ γ : ℕ, RiemannBound E K γ) : ℕ := Nat.find h

theorem riemannBound_genusOf (h : ∃ γ : ℕ, RiemannBound E K γ) :
    RiemannBound E K (genusOf h) := by
  classical
  exact Nat.find_spec h

theorem genusOf_le (h : ∃ γ : ℕ, RiemannBound E K γ) {γ : ℕ} (hγ : RiemannBound E K γ) :
    genusOf h ≤ γ := by
  classical
  exact Nat.find_min' h hγ

/-- The genus is attained: some divisor has `ℓ(D₀) = deg D₀ + 1 - g`. -/
theorem exists_ell_eq_genusOf (hK : IsFunctionField E K) (h : ∃ γ : ℕ, RiemannBound E K γ) :
    ∃ D₀ : Divisor E K, (ell D₀ : ℤ) = divisorDeg D₀ + 1 - genusOf h := by
  have hR := riemannBound_genusOf h
  rcases Nat.eq_zero_or_pos (genusOf h) with h0 | hpos
  · refine ⟨0, ?_⟩
    rw [ell_zero hK, divisorDeg_zero, h0]
    simp
  · have hmin : ¬ RiemannBound E K (genusOf h - 1) := by
      intro hb
      have := genusOf_le h hb
      omega
    simp only [RiemannBound, not_forall, not_le] at hmin
    obtain ⟨D, hD⟩ := hmin
    refine ⟨D, le_antisymm ?_ (hR D)⟩
    push_cast [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hpos.ne')] at hD
    omega

/-- Above a divisor attaining the genus, every divisor attains it. -/
theorem ell_eq_of_le (hK : IsFunctionField E K) (h : ∃ γ : ℕ, RiemannBound E K γ)
    {D₀ B : Divisor E K} (hD₀ : (ell D₀ : ℤ) = divisorDeg D₀ + 1 - genusOf h) (hle : D₀ ≤ B) :
    (ell B : ℤ) = divisorDeg B + 1 - genusOf h := by
  have := finiteDimensional_riemannRochSpace hK D₀
  have hnn : 0 ≤ B - D₀ := sub_nonneg.mpr hle
  have h1 := (finite_and_ell_add_le hK D₀ hnn).2
  rw [add_sub_cancel, divisorDeg_sub] at h1
  have h2 := riemannBound_genusOf h B
  omega

/-! ### The diagonal map -/

/-- The diagonal embedding `K → 𝔸` as an `E`-linear map. -/
def diagonalAdeleₗ (hK : IsFunctionField E K) : K →ₗ[E] Adele E K where
  toFun := diagonalAdele hK
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem eq_diagonalAdele_of_mem_principalAdeles (hK : IsFunctionField E K) {α : Adele E K}
    (hα : α ∈ principalAdeles E K) : ∃ x : K, α = diagonalAdele hK x := by
  obtain ⟨x, hx⟩ := hα
  exact ⟨x, Subtype.ext (funext hx)⟩

/-! ### The key count -/

section KeyCount

variable (hK : IsFunctionField E K) {A B : Divisor E K}

/-- The map `𝔸(B) / 𝔸(A) → 𝔸 / (𝔸(A) + K)`. -/
noncomputable def adeleIndexMap :
    RelQuot (adelesOf A) (adelesOf B) →ₗ[E] Adele E K ⧸ (adelesOf A ⊔ principalAdeles E K) :=
  Submodule.liftQ _ ((Submodule.mkQ _).comp (adelesOf B).subtype) (by
    intro y hy
    rw [Submodule.mem_comap] at hy
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    exact Submodule.mem_sup_left hy)

theorem adeleIndexMap_mk (y : adelesOf B) :
    adeleIndexMap (A := A) (Submodule.Quotient.mk y) = Submodule.Quotient.mk (y : Adele E K) :=
  rfl

/-- The map `L(B) → 𝔸(B) / 𝔸(A)`, `x ↦ [x]`. -/
noncomputable def riemannRochToRelQuot :
    riemannRochSpace B →ₗ[E] RelQuot (adelesOf A) (adelesOf B) :=
  (Submodule.mkQ _).comp (LinearMap.codRestrict (adelesOf B)
    ((diagonalAdeleₗ hK).comp (riemannRochSpace B).subtype)
    (fun x => (diagonalAdele_mem_adelesOf_iff hK x B).mpr x.2))

theorem ker_riemannRochToRelQuot :
    LinearMap.ker (riemannRochToRelQuot hK (A := A) (B := B)) =
      (riemannRochSpace A).comap (riemannRochSpace B).subtype := by
  ext x
  rw [LinearMap.mem_ker, Submodule.mem_comap]
  change Submodule.Quotient.mk _ = (0 : RelQuot (adelesOf A) (adelesOf B)) ↔ _
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
  exact diagonalAdele_mem_adelesOf_iff hK x A

theorem range_riemannRochToRelQuot (hAB : A ≤ B) :
    LinearMap.range (riemannRochToRelQuot hK (A := A) (B := B)) =
      LinearMap.ker (adeleIndexMap (A := A) (B := B)) := by
  ext z
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  constructor
  · rintro ⟨x, hx⟩
    rw [LinearMap.mem_ker, ← hx]
    change Submodule.Quotient.mk (diagonalAdele hK (x : K)) = _
    rw [Submodule.Quotient.mk_eq_zero]
    exact Submodule.mem_sup_right (diagonalAdele_mem_principalAdeles hK _)
  · intro hy
    rw [LinearMap.mem_ker, adeleIndexMap_mk, Submodule.Quotient.mk_eq_zero,
      Submodule.mem_sup] at hy
    obtain ⟨a, ha, c, hc, hac⟩ := hy
    obtain ⟨x, rfl⟩ := eq_diagonalAdele_of_mem_principalAdeles hK hc
    have hxB : diagonalAdele hK x ∈ adelesOf B := by
      have : diagonalAdele hK x = (y : Adele E K) - a := by rw [← hac]; abel
      rw [this]
      exact sub_mem y.2 (adelesOf_mono hAB ha)
    refine ⟨⟨x, (diagonalAdele_mem_adelesOf_iff hK x B).mp hxB⟩, ?_⟩
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk y
    rw [Submodule.Quotient.eq, Submodule.mem_comap]
    rw [Submodule.subtype_apply]
    convert neg_mem ha using 1
    change diagonalAdele hK x - (y : Adele E K) = -a
    rw [← hac]
    abel

include hK in
/-- **Stichtenoth, Lemma 1.5.3.** For `A ≤ B` the image of `𝔸(B)` in `𝔸 / (𝔸(A) + K)` has
dimension `(deg B - ℓ(B)) - (deg A - ℓ(A))`. -/
theorem finrank_range_adeleIndexMap (hAB : A ≤ B) :
    FiniteDimensional E (LinearMap.range (adeleIndexMap (A := A) (B := B))) ∧
      (Module.finrank E (LinearMap.range (adeleIndexMap (A := A) (B := B))) : ℤ) =
        (divisorDeg B - ell B) - (divisorDeg A - ell A) := by
  have hnn : 0 ≤ B - A := sub_nonneg.mpr hAB
  obtain ⟨hfin, hdim⟩ := finrank_relQuot_adelesOf_add hK A hnn
  rw [add_sub_cancel] at hfin hdim
  rw [divisorDeg_sub] at hdim
  refine ⟨inferInstance, ?_⟩
  have h1 := LinearMap.finrank_range_add_finrank_ker (adeleIndexMap (A := A) (B := B))
  have hfB := finiteDimensional_riemannRochSpace hK B
  have h2 := LinearMap.finrank_range_add_finrank_ker (riemannRochToRelQuot hK (A := A) (B := B))
  rw [range_riemannRochToRelQuot hK hAB, ker_riemannRochToRelQuot hK] at h2
  have h3 : Module.finrank E ((riemannRochSpace A).comap (riemannRochSpace B).subtype) = ell A :=
    (Submodule.comapSubtypeEquivOfLe (riemannRochSpace_mono hAB)).finrank_eq
  rw [h3] at h2
  have eB : ell B = Module.finrank E (riemannRochSpace B) := rfl
  omega

end KeyCount

/-- **`𝔸 = 𝔸(B) + K`** whenever `B` dominates a divisor attaining the genus. -/
theorem adelesOf_sup_principalAdeles_eq_top (hK : IsFunctionField E K)
    (h : ∃ γ : ℕ, RiemannBound E K γ) {D₀ B : Divisor E K}
    (hD₀ : (ell D₀ : ℤ) = divisorDeg D₀ + 1 - genusOf h) (hle : D₀ ≤ B) :
    adelesOf B ⊔ principalAdeles E K = ⊤ := by
  rw [eq_top_iff]
  intro α _
  -- a divisor `B'` ≥ `B` with `α ∈ 𝔸(B')`
  have hfin : {P : Place E K | 1 < P.v ((α : Place E K → K) P)}.Finite := α.2
  set Dα : Divisor E K := Finsupp.onFinset hfin.toFinset
    (fun P => if 1 < P.v ((α : Place E K → K) P) then -P.ord ((α : Place E K → K) P) else 0)
    (by
      intro P hP
      by_contra hn
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hn
      simp [hn] at hP) with hDα
  set B' : Divisor E K := B ⊔ Dα
  have hBB' : B ≤ B' := le_sup_left
  have hαB' : α ∈ adelesOf B' := by
    intro P
    have h1 : P.v ((α : Place E K → K) P) ≤ WithZero.exp (Dα P) := by
      rw [hDα, Finsupp.onFinset_apply]
      split_ifs with hp
      · have hne : (α : Place E K → K) P ≠ 0 := fun h0 => by simp [h0] at hp
        rw [P.v_eq_exp_ord hne]
      · rw [WithZero.exp_zero]
        exact not_lt.mp hp
    exact h1.trans (WithZero.exp_le_exp.mpr (le_sup_right (a := B) (b := Dα) P))
  -- the image of `𝔸(B')` in `𝔸 / (𝔸(B) + K)` is zero
  obtain ⟨_, hdim⟩ := finrank_range_adeleIndexMap hK hBB'
  have hB := ell_eq_of_le hK h hD₀ hle
  have hB'R := riemannBound_genusOf h B'
  have hzero : Module.finrank E (LinearMap.range (adeleIndexMap (A := B) (B := B'))) = 0 := by
    omega
  have hmem := LinearMap.mem_range_self (adeleIndexMap (A := B) (B := B'))
    (Submodule.Quotient.mk ⟨α, hαB'⟩)
  rwa [Submodule.finrank_eq_zero.mp hzero, Submodule.mem_bot, adeleIndexMap_mk,
    Submodule.Quotient.mk_eq_zero] at hmem

variable (E K) in
/-- The index of speciality `i(A) = dim 𝔸 / (𝔸(A) + K)`. -/
noncomputable def specialityIndex (A : Divisor E K) : ℕ :=
  Module.finrank E (Adele E K ⧸ (adelesOf A ⊔ principalAdeles E K))

/-- **Riemann–Roch, first form** (Stichtenoth, Theorem 1.5.4).  The index of speciality is finite
and `ℓ(A) - i(A) = deg A + 1 - g`. -/
theorem riemannRoch_index (hK : IsFunctionField E K) (h : ∃ γ : ℕ, RiemannBound E K γ)
    (A : Divisor E K) :
    FiniteDimensional E (Adele E K ⧸ (adelesOf A ⊔ principalAdeles E K)) ∧
      (ell A : ℤ) - specialityIndex E K A = divisorDeg A + 1 - genusOf h := by
  obtain ⟨D₀, hD₀⟩ := exists_ell_eq_genusOf hK h
  obtain ⟨B, hAB, hD₀B⟩ : ∃ B, A ≤ B ∧ D₀ ≤ B := ⟨A ⊔ D₀, le_sup_left, le_sup_right⟩
  have htop := adelesOf_sup_principalAdeles_eq_top hK h hD₀ hD₀B
  -- the image of `𝔸(B)` is everything
  have hrange : LinearMap.range (adeleIndexMap (A := A) (B := B)) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    obtain ⟨α, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    have hα : α ∈ adelesOf B ⊔ principalAdeles E K := by rw [htop]; trivial
    obtain ⟨y, hy, c, hc, rfl⟩ := Submodule.mem_sup.mp hα
    refine ⟨Submodule.Quotient.mk ⟨y, hy⟩, ?_⟩
    rw [adeleIndexMap_mk, Submodule.Quotient.eq]
    change y - (y + c) ∈ _
    rw [sub_add_cancel_left]
    exact neg_mem (Submodule.mem_sup_right hc)
  obtain ⟨hfin, hdim⟩ := finrank_range_adeleIndexMap hK hAB
  have hB' := ell_eq_of_le hK h hD₀ hD₀B
  rw [hrange] at hfin hdim
  have hfin' : FiniteDimensional E (Adele E K ⧸ (adelesOf A ⊔ principalAdeles E K)) :=
    (LinearEquiv.ofTop ⊤ rfl).finiteDimensional
  refine ⟨hfin', ?_⟩
  rw [finrank_top] at hdim
  rw [specialityIndex]
  omega

end MaximalLinearCombinations.Weil
