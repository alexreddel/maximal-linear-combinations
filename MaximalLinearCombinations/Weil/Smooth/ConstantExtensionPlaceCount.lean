module

public import MaximalLinearCombinations.Weil.Smooth.BoundedPlaceDegree
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Counting degree-one places by their restrictions

For a degree-`d` extension of constants, each place whose degree divides
`d` contributes exactly its degree to the rational-place count of the
extended field. The local calculation can be used fiber by fiber.
-/

@[expose] public section

namespace MaximalLinearCombinations.Weil

variable {E K F L : Type*} [Field E] [Field K] [Field F] [Field L]
  [Algebra E K] [Algebra F L]

/-- Sum the cardinalities of the fibers of restriction. Places outside the
degree-divisibility set contribute empty fibers. -/
theorem ncard_degreeOnePlaces_eq_sum_deg_dvd_of_fibers [Finite E]
    (hK : IsFunctionField E K) {d : ℕ} (hd : 0 < d)
    (restrict : degreeOnePlaces F L → Place E K)
    (hfinite : ∀ P : Place E K, Finite {Q // restrict Q = P})
    (hcard : ∀ P : Place E K,
      Nat.card {Q // restrict Q = P} = if P.deg ∣ d then P.deg else 0) :
    ∃ h : {P : Place E K | P.deg ∣ d}.Finite,
      (degreeOnePlaces F L).ncard = ∑ P ∈ h.toFinset, P.deg := by
  classical
  let h := finite_places_deg_dvd hK hd
  refine ⟨h, ?_⟩
  let S := h.toFinset
  have hdiv (Q : degreeOnePlaces F L) : (restrict Q).deg ∣ d := by
    by_contra hnd
    have := hfinite (restrict Q)
    have : Nonempty {Q' // restrict Q' = restrict Q} := ⟨⟨Q, rfl⟩⟩
    simpa [hcard, hnd] using Nat.card_pos (α := {Q' // restrict Q' = restrict Q})
  let e : degreeOnePlaces F L ≃ Σ P : S, {Q // restrict Q = P.val} :=
    { toFun Q := ⟨⟨restrict Q, h.mem_toFinset.mpr (hdiv Q)⟩, ⟨Q, rfl⟩⟩
      invFun x := x.2.val
      left_inv _ := rfl
      right_inv := by
        rintro ⟨⟨P, hP⟩, Q, hQ⟩
        dsimp at hQ
        subst P
        rfl }
  let _ (P : S) := hfinite P.val
  change Nat.card (degreeOnePlaces F L) = ∑ P ∈ S, P.deg
  calc
    _ = ∑ P : S, Nat.card {Q // restrict Q = P.val} := (Nat.card_congr e).trans Nat.card_sigma
    _ = ∑ P : S, P.val.deg := by
      apply Finset.sum_congr rfl
      intro P _
      have hP : P.val.deg ∣ d := h.mem_toFinset.mp P.prop
      simp [hcard, hP]
    _ = ∑ P ∈ S, P.deg := Finset.sum_coe_sort _ _

end MaximalLinearCombinations.Weil
