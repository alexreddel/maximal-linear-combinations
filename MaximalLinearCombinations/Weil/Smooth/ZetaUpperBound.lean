module

public import MaximalLinearCombinations.Weil.Smooth.ZetaCoefficients
public import MaximalLinearCombinations.Weil.Smooth.BoundedPlaceDegree
public import MaximalLinearCombinations.Weil.Smooth.BombieriDegree
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Two facts for the zeta-function estimates

* A function field over a finite field has finitely many places of each degree, so its places,
  with degree function `Place.deg`, fit the abstract setting of `ZetaCoefficients.lean`.
* `√q ^ (2 n) = q ^ n`, for comparing `N_r` with `√q ^ r` along even `r`.
-/

@[expose] public section

namespace MaximalLinearCombinations.Weil

variable {E K : Type*} [Field E] [Field K] [Algebra E K]

theorem finite_places_deg_eq [Finite E] (hK : IsFunctionField E K) (d : ℕ) :
    {P : Place E K | P.deg = d}.Finite :=
  (finite_places_deg_le hK d).subset fun _ hP => le_of_eq hP

theorem sqrt_pow_two_mul (q : ℝ) (hq : 0 ≤ q) (n : ℕ) : Real.sqrt q ^ (2 * n) = q ^ n := by
  rw [pow_mul, Real.sq_sqrt hq]

end MaximalLinearCombinations.Weil
