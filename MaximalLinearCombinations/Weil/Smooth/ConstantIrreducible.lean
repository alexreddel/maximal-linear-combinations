module

public import MaximalLinearCombinations.Weil.Interface
import Mathlib.Algebra.Polynomial.Eval.Subring
import Mathlib.RingTheory.Polynomial.IsIntegral

/-!
# Irreducibility over the full constant field

An irreducible monic polynomial over the full constant field of a function field
stays irreducible after extending coefficients to the function field. This allows
one to adjoin a generator of a finite constant extension without changing its degree.
-/

@[expose] public section

open Polynomial

namespace MaximalLinearCombinations.Weil

variable {E K : Type*} [Field E] [Field K] [Algebra E K]

/-- If every element of `K` algebraic over `E` lies in `E`, then irreducibility of
monic polynomials is preserved by the coefficient map from `E` to `K`. -/
theorem monic_irreducible_map_of_algebraic_mem_range
    (hconst : ∀ x : K, IsAlgebraic E x → x ∈ Set.range (algebraMap E K))
    {p : E[X]} (hp : p.Monic) (hi : Irreducible p) :
    Irreducible (p.map (algebraMap E K)) := by
  have hp1 : p ≠ 1 := by
    rintro rfl
    exact hi.not_isUnit isUnit_one
  have hpmap1 : p.map (algebraMap E K) ≠ 1 :=
    fun h => hp1 (hp.eq_one_of_map_eq_one _ h)
  apply ((hp.map _).irreducible_iff_lt_natDegree_lt hpmap1).mpr
  intro q hq hdeg hdiv
  have hrange : q ∈ (mapRingHom (algebraMap E K)).range := by
    apply (mem_map_range _).mpr
    exact fun n => hconst _ (isIntegral_coeff_of_dvd p q hp hq hdiv n).isAlgebraic
  obtain ⟨r, rfl⟩ := hrange
  exact (hp.irreducible_iff_lt_natDegree_lt hp1).mp hi r (monic_map_iff.mp hq)
    (by simpa using hdeg) ((map_dvd_map' _).mp hdiv)

/-- Irreducible monic polynomials over the constant field stay irreducible over the
function field. -/
theorem IsFunctionField.irreducible_map_of_monic (hK : IsFunctionField E K)
    {p : E[X]} (hp : p.Monic) (hi : Irreducible p) :
    Irreducible (p.map (algebraMap E K)) :=
  monic_irreducible_map_of_algebraic_mem_range hK.algebraic_mem_range hp hi

end MaximalLinearCombinations.Weil
