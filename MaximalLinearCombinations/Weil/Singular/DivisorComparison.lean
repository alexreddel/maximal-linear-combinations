module

public import MaximalLinearCombinations.Weil.Singular.RiemannInequality

/-!
# Comparing Riemann–Roch dimensions

Lowering a divisor costs at most the degree of the effective divisor removed.
-/

@[expose] public section

namespace MaximalLinearCombinations.Weil

variable {E K : Type*} [Field E] [Field K] [Algebra E K]

private noncomputable abbrev effectiveDivisor :
    (Place E K →₀ ℕ) →+ Divisor E K :=
  Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ)

private theorem sub_effective_le (D : Divisor E K) (G : Place E K →₀ ℕ) :
    ∀ P, (D - effectiveDivisor G : Divisor E K) P ≤ D P := by
  intro P
  rw [Finsupp.sub_apply]
  exact sub_le_self _ (Int.natCast_nonneg _)

private theorem finiteDimensional_riemannRochSpace_of_le {D A : Divisor E K}
    (h : ∀ P, D P ≤ A P) [FiniteDimensional E (riemannRochSpace A)] :
    FiniteDimensional E (riemannRochSpace D) := by
  let f := Submodule.inclusion (riemannRochSpace_mono h)
  exact FiniteDimensional.of_injective f (Submodule.inclusion_injective _)

private theorem ell_le_ell_sub_effective
    (hfinite : ∀ P : Place E K,
      FiniteDimensional E (P.valuationRing ⧸ P.maximalIdeal.comap P.valuationRing.subtype))
    (G : Place E K →₀ ℕ) (A : Divisor E K) [FiniteDimensional E (riemannRochSpace A)] :
    (ell A : ℤ) ≤ (ell (A - effectiveDivisor G) : ℤ) + divisorDeg (effectiveDivisor G) := by
  classical
  induction G using Finsupp.induction_linear generalizing A with
  | zero =>
    simp [divisorDeg]
  | add G H ihG ihH =>
    have := finiteDimensional_riemannRochSpace_of_le (sub_effective_le A G)
    have h₁ := ihG A
    have h₂ := ihH (A - effectiveDivisor G)
    rw [map_add, divisorDeg_add, ← sub_sub]
    linarith
  | single P n =>
    induction n generalizing A with
    | zero => simp [divisorDeg]
    | succ n ih =>
      have hG : effectiveDivisor (Finsupp.single P (n + 1)) =
          Finsupp.single P (1 : ℤ) + effectiveDivisor (Finsupp.single P n) := by
        simp [effectiveDivisor, Finsupp.mapRange_single, ← Finsupp.single_add, add_comm]
      have := hfinite P
      have : FiniteDimensional E (riemannRochSpace (A - Finsupp.single P 1)) := by
        apply finiteDimensional_riemannRochSpace_of_le (A := A)
        intro Q
        by_cases h : P = Q
        · subst Q
          simp
        · simp [h]
      have h₁ : (ell A : ℤ) ≤ (ell (A - Finsupp.single P 1) : ℤ) + (P.deg : ℤ) := by
        exact_mod_cast ell_le_ell_sub_single_add_deg A P
      have h₂ := ih (A - Finsupp.single P 1)
      rw [hG, divisorDeg_add, divisorDeg_single, one_mul, ← sub_sub]
      linarith

/-- Removing an effective divisor reduces the dimension by at most its degree. -/
theorem ell_le_ell_sub_add_divisorDeg_of_effective (A G : Divisor E K)
    [FiniteDimensional E (riemannRochSpace A)]
    (hfinite : ∀ P : Place E K,
      FiniteDimensional E (P.valuationRing ⧸ P.maximalIdeal.comap P.valuationRing.subtype))
    (hG : ∀ P, 0 ≤ G P) : (ell A : ℤ) ≤ (ell (A - G) : ℤ) + divisorDeg G := by
  let Gnat := G.mapRange Int.toNat Int.toNat_zero
  have heq : effectiveDivisor Gnat = G := by
    ext P
    change ((G P).toNat : ℤ) = G P
    exact Int.toNat_of_nonneg (hG P)
  simpa only [heq] using ell_le_ell_sub_effective hfinite Gnat A

/-- An effective divisor has at most degree plus one independent sections when the zero
divisor has dimension one. -/
theorem ell_le_divisorDeg_add_one_of_effective (A : Divisor E K)
    [FiniteDimensional E (riemannRochSpace A)]
    (hfinite : ∀ P : Place E K,
      FiniteDimensional E (P.valuationRing ⧸ P.maximalIdeal.comap P.valuationRing.subtype))
    (hA : ∀ P, 0 ≤ A P) (hzero : ell (0 : Divisor E K) = 1) :
    (ell A : ℤ) ≤ divisorDeg A + 1 := by
  have h := ell_le_ell_sub_add_divisorDeg_of_effective A A hfinite hA
  rw [sub_self, hzero, Nat.cast_one, add_comm] at h
  exact h

/-- The Riemann–Roch inequality descends from a larger divisor to a smaller one. -/
theorem riemannInequality_of_le
    {D A : Divisor E K} {γ : ℕ} (hD : ∀ P, D P ≤ A P)
    [FiniteDimensional E (riemannRochSpace A)]
    (hfinite : ∀ P : Place E K,
      FiniteDimensional E (P.valuationRing ⧸ P.maximalIdeal.comap P.valuationRing.subtype))
    (hA : divisorDeg A + 1 - (γ : ℤ) ≤ (ell A : ℤ)) :
    divisorDeg D + 1 - (γ : ℤ) ≤ (ell D : ℤ) := by
  have hd := ell_le_ell_sub_add_divisorDeg_of_effective A (A - D) hfinite
    (fun P => sub_nonneg.mpr (hD P))
  rw [sub_sub_cancel] at hd
  have hadd : divisorDeg D + divisorDeg (A - D) = divisorDeg A := by
    rw [← divisorDeg_add, add_comm D, sub_add_cancel]
  linarith

end MaximalLinearCombinations.Weil
