module

public import MaximalLinearCombinations.Weil.Smooth.ConstantExtension
public import MaximalLinearCombinations.Weil.Smooth.PlaceTransport
public import MaximalLinearCombinations.Weil.Smooth.WeilFromLowerBound
public import Mathlib.FieldTheory.Finiteness

/-!
# Point counts in towers of constant fields

Iterating extension of constants is canonically the same as extending
directly. A lower count along a progression after extending the constants
then transfers to a rescaled progression for the original field.
-/

@[expose] public section

open scoped TensorProduct

namespace MaximalLinearCombinations.Weil

variable {E F G K : Type*} [Field E] [Field F] [Field G] [Field K]
  [Algebra E K] [Algebra E F]

/-- Extending constants in two stages gives the same rational-place count as the
direct extension. The tensor algebra equivalence preserves the residue degrees. -/
theorem ncard_degreeOnePlaces_constantExtension_tower [Finite E] [Finite F]
    [Algebra E G] [Algebra F G] [IsScalarTower E F G]
    [FiniteDimensional E F] [FiniteDimensional F G] [FiniteDimensional E G]
    (hK : IsFunctionField E K) :
    letI := hK.constantExtensionField (E' := F)
    letI := (hK.constantExtension (E' := F)).constantExtensionField (E' := G)
    letI := hK.constantExtensionField (E' := G)
    (degreeOnePlaces G (G ⊗[F] (F ⊗[E] K))).ncard =
      (degreeOnePlaces G (G ⊗[E] K)).ncard := by
  let _ := hK.constantExtensionField (E' := F)
  let _ := (hK.constantExtension (E' := F)).constantExtensionField (E' := G)
  let _ := hK.constantExtensionField (E' := G)
  let e := Algebra.TensorProduct.cancelBaseChange E F G G K
  apply Nat.card_congr (Equiv.subtypeEquiv (Place.equivMapAlgEquiv e) ?_)
  intro P
  change P.deg = 1 ↔ (P.mapAlgEquiv e).deg = 1
  rw [P.deg_mapAlgEquiv]

/-- Transfer the lower-count estimate through a constant extension once its weighted
place counts are identified with the corresponding subsequence of the original counts. -/
theorem placeCountLowerBound_of_constantExtension_of_count_eq [Fintype E] [Fintype F]
    [FiniteDimensional E F] (hK : IsFunctionField E K)
    (hCount : letI := hK.constantExtensionField (E' := F)
      ∀ r : ℕ, 0 < r →
        placeSum (Place.deg (E := F) (K := F ⊗[E] K)) r =
          placeSum (Place.deg (E := E) (K := K)) (Module.finrank E F * r))
    (hLower : letI := hK.constantExtensionField (E' := F)
      PlaceCountLowerBound F (F ⊗[E] K)) :
    PlaceCountLowerBound E K := by
  let _ := hK.constantExtensionField (E' := F)
  obtain ⟨C, s, N, hs, hN⟩ := hLower
  let d := Module.finrank E F
  have hd : 0 < d := Module.finrank_pos
  have hcard : (Fintype.card F : ℝ) = (Fintype.card E : ℝ) ^ d := by
    exact_mod_cast (Module.card_eq_pow_finrank (K := E) (V := F))
  have hsqrt (m : ℕ) :
      Real.sqrt ((Fintype.card E : ℝ) ^ m) = Real.sqrt (Fintype.card E) ^ m := by
    induction m with
    | zero => simp
    | succ m ih =>
        rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]
  refine ⟨C, d * s, max N 1, mul_ne_zero hd.ne' hs, fun n hn => ?_⟩
  have hn0 : 0 < n := by omega
  have hsn := Nat.mul_pos (Nat.pos_of_ne_zero hs) hn0
  have h := hN n ((le_max_left N 1).trans hn)
  rw [hCount _ hsn, hcard, hsqrt, ← pow_mul, ← pow_mul] at h
  simpa [d, Nat.mul_assoc] using h

end MaximalLinearCombinations.Weil
