module

public import MaximalLinearCombinations.Weil.Smooth.BoundedPlaceDegree
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Finiteness.Cardinality

/-!
# Detecting place degrees by Frobenius

If the `q^n` power fixes the residue of every regular function at a place,
then the place's degree divides `n`. An automorphism of an extension field
fixing the base field gives this test at a place below any of its twisted places.
-/

@[expose] public section

namespace MaximalLinearCombinations.Weil.Place

variable {E K : Type*} [Field E] [Fintype E] [Field K] [Algebra E K]

/-- If every regular element satisfies the Frobenius congruence, the residue degree
divides its exponent index. -/
theorem deg_dvd_of_frobenius_congruence (P : Place E K) (hK : IsFunctionField E K) {n : ℕ}
    (h : ∀ z : K, P.v z ≤ 1 → P.v (z ^ Fintype.card E ^ n - z) < 1) : P.deg ∣ n := by
  let : Valuation.IsTrivialOn E P.v := ⟨P.trivial_on⟩
  let O := P.v.valuationSubring
  let S := IsLocalRing.ResidueField O
  have := P.finiteDimensional_residue hK
  have : FiniteDimensional E S := Module.Finite.equiv P.residueLinearEquiv
  have : Finite S := Module.finite_of_finite E
  have hdeg : P.deg = Module.finrank E S := P.residueLinearEquiv.finrank_eq
  rw [hdeg, ← FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic, orderOf_dvd_iff_pow_eq_one]
  ext a
  rw [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate]
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective (R := O) a
  change (IsLocalRing.residue O x) ^ (Fintype.card E ^ n) = IsLocalRing.residue O x
  rw [← sub_eq_zero, ← map_pow, ← map_sub, IsLocalRing.residue_eq_zero_iff]
  exact (Valuation.mem_maximalIdeal_iff K P.v).mpr (h (x : K) x.property)

/-- A twisted place for an automorphism fixing `K` can lie only over a place of `K`
whose degree divides the Frobenius exponent index. -/
theorem deg_dvd_of_twisted_place {L : Type*} [Field L] [Algebra E L] [Algebra K L]
    (hK : IsFunctionField E K) (P : Place E K) (Q : Place E L)
    (hreg : ∀ z : K, Q.v (algebraMap K L z) ≤ 1 ↔ P.v z ≤ 1)
    (hvan : ∀ z : K, Q.v (algebraMap K L z) < 1 ↔ P.v z < 1)
    (σ : L ≃ₐ[K] L) {n : ℕ}
    (h : ∀ z : L, Q.v z ≤ 1 → Q.v (z ^ Fintype.card E ^ n - σ z) < 1) : P.deg ∣ n := by
  refine P.deg_dvd_of_frobenius_congruence hK fun z hz => (hvan _).mp ?_
  have ht := h (algebraMap K L z) ((hreg z).mpr hz)
  rwa [σ.commutes, ← map_pow, ← map_sub] at ht

end MaximalLinearCombinations.Weil.Place
