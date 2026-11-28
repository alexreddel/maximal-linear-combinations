module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic.LinearCombination

/-!
# The parameter of the cubic family

Over a finite field `k` with more than two elements there is `τ ≠ -3` such that the cubic
`U³ + τ U + 1` has no root in `k` (and so is irreducible over `k`).

The roots `u ≠ 0` of such cubics correspond to `τ = -u² - u⁻¹`.  If this map from `kˣ` to `k`
were injective it would miss exactly one value, and summing over its image would show that the
missing value is `0`; but `0` is the image of `-1`.  So the map misses at least two values, and
one of them is not `-3`.
-/

@[expose] public section

namespace MaximalLinearCombinations

/-- **The parameter of the cubic family.** Over a finite field with more than two elements there is
`τ ≠ -3` such that `U³ + τ U + 1` has no root. -/
theorem exists_cubic_no_root (k : Type*) [Field k] [Finite k] (hq : 2 < Nat.card k) :
    ∃ τ : k, τ ≠ -3 ∧ ∀ u : k, u ^ 3 + τ * u + 1 ≠ 0 := by
  classical
  let := Fintype.ofFinite k
  rw [Nat.card_eq_fintype_card] at hq
  by_cases h3 : Fintype.card k = 3
  · have h30 : (3 : k) = 0 := by
      have h := FiniteField.cast_card_eq_zero k
      rw [h3] at h
      exact_mod_cast h
    refine ⟨2, fun h => one_ne_zero (α := k) (by linear_combination 2 * h30 - h), fun u hu => ?_⟩
    have hu3 : u ^ 3 = u := by
      have h := FiniteField.pow_card u
      rwa [h3] at h
    exact one_ne_zero (α := k) (by linear_combination hu - hu3 - u * h30)
  · have hq4 : 3 < Fintype.card k := by omega
    let f : kˣ → k := fun u => -(u : k) ^ 2 - (u : k)⁻¹
    let S : Finset k := Finset.univ.image f
    have hunits : Fintype.card kˣ = Fintype.card k - 1 := Fintype.card_units k
    have hS : S.card + 2 ≤ Fintype.card k := by
      by_contra hcon
      have hSle : S.card ≤ Fintype.card kˣ := Finset.card_image_le.trans (by simp)
      have hScard : S.card = (Finset.univ : Finset kˣ).card := by
        rw [Finset.card_univ]
        omega
      have hinj : Set.InjOn f (Finset.univ : Finset kˣ) := Finset.card_image_iff.mp hScard
      have h2 : ∑ u : kˣ, (u : k) ^ 2 = 0 := by
        have h := FiniteField.sum_pow_units k 2
        have hnd : ¬(Fintype.card k - 1 ∣ 2) := fun hd => by
          have := Nat.le_of_dvd (by norm_num) hd
          omega
        simp only [hnd, ↓reduceIte] at h
        simpa using h
      have h1 : ∑ u : kˣ, (u : k)⁻¹ = 0 := by
        have h := FiniteField.sum_pow_units k 1
        have hnd : ¬(Fintype.card k - 1 ∣ 1) := fun hd => by
          have := Nat.le_of_dvd (by norm_num) hd
          omega
        simp only [hnd, ↓reduceIte] at h
        rw [← Equiv.sum_comp (Equiv.inv kˣ)] at h
        simpa using h
      have hsumf : ∑ u : kˣ, f u = 0 := by
        simp only [f, Finset.sum_sub_distrib, Finset.sum_neg_distrib, h2, h1, neg_zero, sub_zero]
      have hsumS : ∑ v ∈ S, v = 0 := by
        rw [Finset.sum_image fun x hx y hy h => hinj hx hy h]
        exact hsumf
      have hsumall : ∑ v : k, v = 0 := by
        simpa using FiniteField.sum_pow_lt_card_sub_one k 1 (by omega)
      have hcompl : Sᶜ.card = 1 := by
        rw [Finset.card_compl]
        omega
      obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hcompl
      have hsumc : ∑ v ∈ Sᶜ, v = 0 := by
        have h := Finset.sum_add_sum_compl S fun v => v
        rwa [hsumS, hsumall, zero_add] at h
      rw [hc, Finset.sum_singleton] at hsumc
      have h0S : (0 : k) ∈ S := Finset.mem_image.mpr ⟨-1, Finset.mem_univ _, by simp [f]⟩
      have h0c : (0 : k) ∈ Sᶜ := by rw [hc, hsumc, Finset.mem_singleton]
      exact Finset.mem_compl.mp h0c h0S
    have hcompl : 1 < Sᶜ.card := by
      rw [Finset.card_compl]
      omega
    obtain ⟨τ, hτS, hτ⟩ := Finset.exists_mem_ne hcompl (-3)
    refine ⟨τ, hτ, fun u hu => Finset.mem_compl.mp hτS ?_⟩
    have hu0 : u ≠ 0 := by
      rintro rfl
      simp at hu
    refine Finset.mem_image.mpr ⟨Units.mk0 u hu0, Finset.mem_univ _, ?_⟩
    simp only [f, Units.val_mk0]
    field_simp
    linear_combination -hu

end MaximalLinearCombinations
