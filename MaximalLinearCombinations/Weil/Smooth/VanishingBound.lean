module

public import MaximalLinearCombinations.Weil.Smooth.PoleDivisor

/-!
# Vanishing under a pole bound

For a nonzero function in `L(D)` with `D` effective, the pole divisor lies below `D` and
has the same degree as the zero divisor. This bounds the sum of prescribed vanishing
multiplicities weighted by the degrees of the places.
-/

@[expose] public section

namespace MaximalLinearCombinations.Weil

variable {E K : Type*} [Field E] [Field K] [Algebra E K]

/-- The multiplicity of a place in the zero divisor is the positive part of the order. -/
theorem zeroDivisor_apply (hK : IsFunctionField E K) {f : K} (hf : f ≠ 0) (P : Place E K) :
    zeroDivisor f P = max 0 (P.ord f) := by
  classical
  have h : 1 < P.v f⁻¹ ↔ 0 < P.ord f := by
    rw [P.v_eq_exp_ord (inv_ne_zero hf), P.ord_inv, neg_neg, ← WithZero.exp_zero,
      WithZero.exp_lt_exp]
  simp only [zeroDivisor, poleDivisor_apply hK, P.ord_inv, neg_neg, h]
  split_ifs with hpos
  · exact (max_eq_right hpos.le).symm
  · exact (max_eq_left (le_of_not_gt hpos)).symm

/-- An effective divisor whose Riemann–Roch space contains `f` bounds its pole divisor. -/
theorem poleDivisor_le_of_mem_riemannRochSpace (hK : IsFunctionField E K) {f : K} (hf : f ≠ 0)
    {D : Divisor E K} (hD : 0 ≤ D) (hfD : f ∈ riemannRochSpace D) :
    poleDivisor f ≤ D := by
  classical
  intro P
  rw [poleDivisor_apply hK]
  split_ifs
  · apply WithZero.exp_le_exp.mp
    rw [← P.v_eq_exp_ord hf]
    exact mem_riemannRochSpace.mp hfD P
  · exact hD P

/-- The degree-weighted sum of lower bounds on the vanishing orders of a nonzero `f` in `L(D)`
is at most the degree of an effective divisor `D`. -/
theorem sum_vanishing_mul_deg_le_divisorDeg (hK : IsFunctionField E K) {f : K} (hf : f ≠ 0)
    {D : Divisor E K} (hD : 0 ≤ D) (hfD : f ∈ riemannRochSpace D)
    (s : Finset (Place E K)) (m : Place E K → ℤ) (hm : ∀ P ∈ s, m P ≤ P.ord f) :
    ∑ P ∈ s, m P * (P.deg : ℤ) ≤ divisorDeg D := by
  classical
  let Z := zeroDivisor (E := E) f
  have hdeg : divisorDeg Z = divisorDeg (poleDivisor (E := E) f) := by
    have h := divisorDeg_principalDivisor hK hf
    rwa [principalDivisor, divisorDeg_sub, sub_eq_zero] at h
  have hdegD : divisorDeg (poleDivisor (E := E) f) ≤ divisorDeg D := by
    have hpole := poleDivisor_le_of_mem_riemannRochSpace hK hf hD hfD
    have h := divisorDeg_nonneg (sub_nonneg.mpr hpole)
    rwa [divisorDeg_sub, sub_nonneg] at h
  calc
    _ ≤ ∑ P ∈ s, Z P * (P.deg : ℤ) := Finset.sum_le_sum fun P hP =>
      mul_le_mul_of_nonneg_right ((hm P hP).trans (by
        rw [show Z P = _ from zeroDivisor_apply hK hf P]
        exact le_max_right _ _)) (Int.natCast_nonneg P.deg)
    _ ≤ ∑ P ∈ s ∪ Z.support, Z P * (P.deg : ℤ) :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun P _ _ =>
        mul_nonneg (poleDivisor_nonneg hK f⁻¹ P) (Int.natCast_nonneg P.deg)
    _ = divisorDeg Z := by
      symm
      exact Finsupp.sum_of_support_subset _ Finset.subset_union_right _ (fun _ _ => zero_mul _)
    _ ≤ divisorDeg D := hdeg.trans_le hdegD

end MaximalLinearCombinations.Weil
