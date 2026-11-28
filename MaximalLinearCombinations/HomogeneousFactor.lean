module

public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors

/-!
# Factors of homogeneous polynomials are homogeneous

Over an integral domain, if a product `A * B` is a nonzero homogeneous polynomial, then both `A`
and `B` are homogeneous, and their degrees add up to the degree of the product.

The proof compares the total degree (the largest degree of a monomial) with the order (the
smallest degree of a monomial).  Both are additive on products over a domain, and a polynomial
is homogeneous exactly when the two agree.
-/

@[expose] public section

open MvPolynomial

namespace MaximalLinearCombinations

variable {σ R : Type*} [CommRing R]

private theorem order_le_totalDegree {A : MvPolynomial σ R} (hA : A ≠ 0) :
    (A : MvPowerSeries σ R).order ≤ A.totalDegree := by
  obtain ⟨m, hm⟩ := ne_zero_iff.mp hA
  calc (A : MvPowerSeries σ R).order ≤ Finsupp.degree m :=
        MvPowerSeries.order_le (by rwa [coeff_coe])
    _ ≤ A.totalDegree := by exact_mod_cast le_totalDegree (mem_support_iff.mpr hm)

private theorem isHomogeneous_of_order_eq {A : MvPolynomial σ R}
    (h : (A : MvPowerSeries σ R).order = A.totalDegree) : A.IsHomogeneous A.totalDegree := by
  intro m hm
  have h1 : (A : MvPowerSeries σ R).order ≤ Finsupp.degree m :=
    MvPowerSeries.order_le (by rwa [coeff_coe])
  have h2 : Finsupp.degree m ≤ A.totalDegree := le_totalDegree (mem_support_iff.mpr hm)
  rw [h] at h1
  have h3 : Finsupp.degree m = A.totalDegree := le_antisymm h2 (by exact_mod_cast h1)
  rw [← h3, Finsupp.degree_eq_weight_one]
  rfl

private theorem order_eq_of_isHomogeneous {F : MvPolynomial σ R} {d : ℕ}
    (hF : F.IsHomogeneous d) (h0 : F ≠ 0) : (F : MvPowerSeries σ R).order = d := by
  rw [MvPowerSeries.order_eq_nat]
  obtain ⟨m, hm⟩ := ne_zero_iff.mp h0
  refine ⟨⟨m, by rwa [coeff_coe], ?_⟩, fun m' hm' => ?_⟩
  · by_contra h
    exact hm (hF.coeff_eq_zero h)
  · rw [coeff_coe]
    exact hF.coeff_eq_zero hm'.ne

/-- If a product of two polynomials over a domain is nonzero and homogeneous, then both factors
are homogeneous, and their degrees add up to the degree of the product. -/
theorem isHomogeneous_of_mul [IsDomain R] {A B : MvPolynomial σ R} {d : ℕ}
    (h : (A * B).IsHomogeneous d) (h0 : A * B ≠ 0) :
    A.IsHomogeneous A.totalDegree ∧ B.IsHomogeneous B.totalDegree ∧
      A.totalDegree + B.totalDegree = d := by
  have hA : A ≠ 0 := left_ne_zero_of_mul h0
  have hB : B ≠ 0 := right_ne_zero_of_mul h0
  have hd : A.totalDegree + B.totalDegree = d := by
    rw [← totalDegree_mul_of_isDomain hA hB, h.totalDegree h0]
  have ho : (A : MvPowerSeries σ R).order + (B : MvPowerSeries σ R).order = d := by
    rw [← MvPowerSeries.order_mul, ← coe_mul, order_eq_of_isHomogeneous h h0]
  have hA' := order_le_totalDegree hA
  have hB' := order_le_totalDegree hB
  obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hA')
  obtain ⟨b, hb⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hB')
  rw [← ha] at hA' ho
  rw [← hb] at hB' ho
  norm_cast at hA' hB' ho
  have haa : a = A.totalDegree := by omega
  have hbb : b = B.totalDegree := by omega
  refine ⟨isHomogeneous_of_order_eq ?_, isHomogeneous_of_order_eq ?_, hd⟩
  · rw [← ha, haa]
  · rw [← hb, hbb]

/-- A divisor of a nonzero homogeneous polynomial over a domain is homogeneous, of degree at most
the degree of that polynomial. -/
theorem isHomogeneous_of_dvd [IsDomain R] {G F : MvPolynomial σ R} {d : ℕ}
    (hF : F.IsHomogeneous d) (hF0 : F ≠ 0) (hGF : G ∣ F) :
    G.IsHomogeneous G.totalDegree ∧ G.totalDegree ≤ d := by
  obtain ⟨H, rfl⟩ := hGF
  obtain ⟨hG, -, hd⟩ := isHomogeneous_of_mul hF hF0
  exact ⟨hG, by omega⟩

end MaximalLinearCombinations
