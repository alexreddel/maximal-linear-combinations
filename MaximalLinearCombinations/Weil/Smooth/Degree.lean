module

public import MaximalLinearCombinations.Weil.Smooth.Place
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The degree of a place is finite

For a place `P` and a nonzero `x` with a zero at `P`, the residue field `O_P / m_P` has dimension
at most `[K : E(x)]` over `E` (Stichtenoth, Proposition 1.1.15).  In particular every place of a
function field has finite, positive degree.
-/

@[expose] public section

open Polynomial IntermediateField
open scoped algebraAdjoinAdjoin

namespace MaximalLinearCombinations.Weil

variable {E K : Type*} [Field E] [Field K] [Algebra E K]

namespace Place

variable (P : Place E K)

/-- The residue field `O_P / m_P`, as an `E`-vector space. -/
abbrev Residue := P.valuationRing ⧸ P.maximalIdeal.comap P.valuationRing.subtype

theorem mem_valuationRing {x : K} : x ∈ P.valuationRing ↔ P.v x ≤ 1 := Iff.rfl

theorem residue_mk_eq_zero {z : P.valuationRing} :
    Submodule.Quotient.mk (p := P.maximalIdeal.comap P.valuationRing.subtype) z = 0 ↔
      P.v (z : K) < 1 := by
  rw [Submodule.Quotient.mk_eq_zero]
  rfl

theorem residue_one_ne_zero :
    Submodule.Quotient.mk (p := P.maximalIdeal.comap P.valuationRing.subtype)
      (⟨1, by simp [mem_valuationRing]⟩ : P.valuationRing) ≠ 0 := by
  rw [Ne, residue_mk_eq_zero]
  simp

/-- Representatives in `O_P` of residues that are linearly independent over `E` are linearly
independent over `E(x)`, for any nonzero `x` with a zero at `P`. -/
theorem linearIndependent_of_residue {x : K} (hx0 : x ≠ 0) (hx : P.v x < 1) {ι : Type*}
    (z : ι → P.valuationRing)
    (hz : LinearIndependent E fun i =>
      Submodule.Quotient.mk (p := P.maximalIdeal.comap P.valuationRing.subtype) (z i)) :
    LinearIndependent E⟮x⟯ fun i => (z i : K) := by
  refine (LinearIndependent.iff_fractionRing (Algebra.adjoin E {x}) E⟮x⟯).mp
    (linearIndependent_of_forall_coeff_zero_ne hx0 _ fun s q hq hsum => ?_)
  obtain ⟨i₀, hi₀s, hqi₀⟩ := hq
  -- `∑ q i (0) z i = -x ∑ (q i).divX (x) z i` lies in the maximal ideal
  set w : P.valuationRing := ∑ i ∈ s, (q i).coeff 0 • z i with hw
  have hwK : (w : K) = -(x * ∑ i ∈ s, aeval x (q i).divX * (z i : K)) := by
    rw [hw, Submodule.coe_sum, eq_neg_iff_add_eq_zero, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← hsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Submodule.coe_smul, Algebra.smul_def, aeval_eq_coeff_zero_add x (q i)]
    ring
  have hwm : P.v (w : K) < 1 := by
    rw [hwK, Valuation.map_neg, map_mul]
    calc P.v x * P.v (∑ i ∈ s, aeval x (q i).divX * (z i : K)) ≤ P.v x * 1 := by
          refine mul_le_mul_right ?_ _
          refine P.v.map_sum_le fun i _ => ?_
          rw [map_mul]
          exact mul_le_one' (valuation_aeval_le_one P.v P.trivial_on hx.le _) (z i).2
      _ < 1 := by rw [mul_one]; exact hx
  have hzero : ∑ i ∈ s, (q i).coeff 0 •
      Submodule.Quotient.mk (p := P.maximalIdeal.comap P.valuationRing.subtype) (z i) = 0 := by
    have h : Submodule.Quotient.mk (p := P.maximalIdeal.comap P.valuationRing.subtype) w =
        ∑ i ∈ s, (q i).coeff 0 •
          Submodule.Quotient.mk (p := P.maximalIdeal.comap P.valuationRing.subtype) (z i) := by
      simp only [hw, ← Submodule.mkQ_apply, map_sum, map_smul]
    rw [← h]
    exact (P.residue_mk_eq_zero).mpr hwm
  exact hqi₀ (linearIndependent_iff'.mp hz s _ hzero i₀ hi₀s)

/-- **Stichtenoth, Proposition 1.1.15.** The residue field of `P` has dimension at most
`[K : E(x)]` for any nonzero `x` with a zero at `P`. -/
theorem finite_residue_and_deg_le {x : K} (hx0 : x ≠ 0) (hx : P.v x < 1)
    [FiniteDimensional E⟮x⟯ K] :
    FiniteDimensional E P.Residue ∧ P.deg ≤ Module.finrank E⟮x⟯ K := by
  have hrank : Module.rank E P.Residue ≤ Module.finrank E⟮x⟯ K := by
    refine rank_le fun s hs => ?_
    choose z hz using fun i : s => Submodule.Quotient.mk_surjective _ (i : P.Residue)
    have hli : LinearIndependent E fun i : s =>
        Submodule.Quotient.mk (p := P.maximalIdeal.comap P.valuationRing.subtype) (z i) := by
      simpa only [hz] using hs
    simpa using (P.linearIndependent_of_residue hx0 hx z hli).fintype_card_le_finrank
  exact ⟨Module.rank_lt_aleph0_iff.mp (hrank.trans_lt Cardinal.natCast_lt_aleph0),
    Module.finrank_le_of_rank_le hrank⟩

/-- An element with a zero at some place is transcendental over `E`. -/
theorem transcendental_of_v_lt_one (hK : IsFunctionField E K) {x : K} (hx0 : x ≠ 0)
    (hx : P.v x < 1) : Transcendental E x := by
  refine hK.transcendental_of_notMem ?_
  rintro ⟨a, rfl⟩
  have ha : a ≠ 0 := by
    rintro rfl
    exact hx0 (map_zero _)
  rw [P.trivial_on a ha] at hx
  exact lt_irrefl _ hx

theorem finiteDimensional_residue (hK : IsFunctionField E K) : FiniteDimensional E P.Residue := by
  obtain ⟨t, ht0, ht⟩ := P.exists_ord_eq_one
  have ht1 : P.v t < 1 := (P.v_lt_one_iff ht0).mpr (by rw [ht]; exact one_pos)
  have := hK.finiteDimensional (P.transcendental_of_v_lt_one hK ht0 ht1)
  exact (P.finite_residue_and_deg_le ht0 ht1).1

/-- Every place of a function field has positive degree. -/
theorem deg_pos (hK : IsFunctionField E K) : 0 < P.deg := by
  have := P.finiteDimensional_residue hK
  have : Nontrivial P.Residue := ⟨⟨_, 0, P.residue_one_ne_zero⟩⟩
  exact Module.finrank_pos

end Place

end MaximalLinearCombinations.Weil
