module

public import MaximalLinearCombinations.Weil.Singular.RiemannInequality
public import Mathlib.RingTheory.Valuation.Integral

/-!
# Integral functions in spaces of pole-bounded functions

An integral function is regular wherever the coefficient ring is regular. A finite
collection of functions regular away from a fixed divisor fits into its large multiples.
-/

@[expose] public section

namespace MaximalLinearCombinations.Weil

variable {E K : Type*} [Field E] [Field K] [Algebra E K]

theorem Place.le_one_of_isIntegral {A : Type*} [CommRing A] [Algebra A K]
    (P : Place E K) (hA : ∀ a : A, P.v (algebraMap A K a) ≤ 1)
    {x : K} (hx : IsIntegral A x) : P.v x ≤ 1 := by
  let g : A →+* P.v.integer := (algebraMap A K).codRestrict _ hA
  let _ : Algebra A P.v.integer := g.toAlgebra
  have : IsScalarTower A P.v.integer K := IsScalarTower.of_algebraMap_eq' rfl
  exact (Valuation.integer.integers P.v).isIntegral_iff_v_le_one.mp (hx.tower_top)

private theorem pole_coefficient_mul_ge {H : Divisor E K} (hH : ∀ P, 0 ≤ H P)
    {P : Place E K} (hP : P ∈ H.support) (n : ℕ) :
    (n : ℤ) ≤ (n • H : Divisor E K) P := by
  have hpos : 1 ≤ H P := by
    have := Finsupp.mem_support_iff.mp hP
    have := hH P
    omega
  rw [Finsupp.nsmul_apply, nsmul_eq_mul]
  simpa using mul_le_mul_of_nonneg_left hpos (Int.natCast_nonneg n)

/-- Finitely many functions regular off an effective divisor all belong to its
sufficiently large multiples. -/
theorem exists_index_mem_riemannRochSpace_of_regular_off
    {ι : Type*} [Finite ι] (H : Divisor E K) (hH : ∀ P, 0 ≤ H P) (x : ι → K)
    (hregular : ∀ i P, H P = 0 → P.v (x i) ≤ 1) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ i, x i ∈ riemannRochSpace (n • H) := by
  classical
  let _ := Fintype.ofFinite ι
  let b (P : Place E K) (i : ι) := (WithZero.log (P.v (x i))).toNat
  let n₀ := H.support.sup fun P => Finset.univ.sup (b P)
  refine ⟨n₀, fun n hn i => mem_riemannRochSpace.mpr fun P => ?_⟩
  by_cases hP : P ∈ H.support
  · obtain h0 | h0 := eq_or_ne (P.v (x i)) 0
    · simp [h0]
    rw [← WithZero.exp_log h0, WithZero.exp_le_exp]
    have hb : b P i ≤ n :=
      (Finset.le_sup (f := b P) (Finset.mem_univ i)).trans
        ((Finset.le_sup (f := fun Q => Finset.univ.sup (b Q)) hP).trans hn)
    exact (show WithZero.log (P.v (x i)) ≤ (n : ℤ) from by dsimp [b] at hb; omega).trans
      (pole_coefficient_mul_ge hH hP n)
  · have hP0 : H P = 0 := Finsupp.notMem_support_iff.mp hP
    simpa [Finsupp.nsmul_apply, hP0] using hregular i P hP0

end MaximalLinearCombinations.Weil
