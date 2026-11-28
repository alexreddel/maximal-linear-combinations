module

public import MaximalLinearCombinations.Weil.Smooth.PlaceCenter
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.RingTheory.Adjoin.Polynomial.Transcendental
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Finiteness.Cardinality

/-!
# Normalizing a polynomial chart of a function field

For a separating transcendental `x`, the integral closure of `E[x]` in `L` is finite over
`E[x]`. A place that is regular on a subring with fraction field `L` has a nonzero center on it.
-/

@[expose] public section

open IntermediateField
open scoped algebraAdjoinAdjoin
open IsDedekindDomain

namespace MaximalLinearCombinations.Weil

variable {E L : Type*} [Field E] [Field L] [Algebra E L] {x : L}

local notation "Coord" => Algebra.adjoin E (Set.singleton x)

local instance : IsScalarTower Coord E⟮x⟯ L := .of_algebraMap_eq' rfl

/-- `IsIntegralClosure.finite` for an abstract base ring; stating it separately keeps instance
search on the chart `E[x]` small. -/
private theorem integralClosure_finite_aux (C F L : Type*)
    [CommRing C] [IsDomain C] [Field F] [Field L]
    [Algebra C F] [Algebra C L] [Algebra F L] [IsScalarTower C F L] [IsFractionRing C F]
    [IsIntegrallyClosed C] [IsNoetherianRing C] [FiniteDimensional F L] [Algebra.IsSeparable F L] :
    Module.Finite C (integralClosure C L) := IsIntegralClosure.finite C F L (integralClosure C L)

/-- The normalization of the polynomial chart is finite over `E[x]`. -/
theorem finite_normalizedCoordinateRing [FiniteDimensional E⟮x⟯ L] [Algebra.IsSeparable E⟮x⟯ L]
    (hx : Transcendental E x) : Module.Finite Coord (integralClosure Coord L) := by
  let : EuclideanDomain Coord := hx.euclideanDomainAdjoin
  exact integralClosure_finite_aux Coord E⟮x⟯ L

/-- A place regular on a fraction-field model has a nonzero center. -/
theorem centerIdeal_ne_bot_of_fraction_field {C : Type*} [CommRing C] [Algebra C L]
    [IsDomain C] [IsFractionRing C L] (P : Place E L)
    (hr : ∀ c : C, P.v (algebraMap C L c) ≤ 1) : P.centerIdeal hr ≠ ⊥ := by
  obtain ⟨t, ht0, ht⟩ := P.exists_ord_eq_one
  have hlt : P.v t < 1 := (P.v_lt_one_iff ht0).mpr (by simp [ht])
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective C t
  have ha : a ≠ 0 := by
    intro h
    exact ht0 (by simp [h])
  have hb0 : algebraMap C L b ≠ 0 := by
    simpa only [map_zero] using
      (IsFractionRing.injective C L).ne (mem_nonZeroDivisors_iff_ne_zero.mp hb)
  have hbv := P.v_pos hb0
  rw [map_div₀, div_lt_iff₀ hbv, one_mul] at hlt
  intro he
  exact ha (Ideal.mem_bot.mp (he ▸ (P.mem_centerIdeal_iff hr a).mpr (hlt.trans_le (hr b))))

end MaximalLinearCombinations.Weil
