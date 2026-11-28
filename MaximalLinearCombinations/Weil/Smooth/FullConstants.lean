module

public import MaximalLinearCombinations.Weil.Interface
public import Mathlib.FieldTheory.AlgebraicClosure
import MaximalLinearCombinations.Weil.Smooth.Independence
import Mathlib.FieldTheory.Tower
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Polynomial.Tower

/-!
# Full constants of finite extensions of rational function fields

If `K` is finite over `E(x)` with `x` transcendental over `E`, its full constant
field is finite over `E`. The same `x` witnesses that `K` is a function field
over those full constants. This applies in particular to Galois closures.
-/

@[expose] public section

open IntermediateField Polynomial
open scoped algebraAdjoinAdjoin

namespace MaximalLinearCombinations.Weil

variable {E K : Type*} [Field E] [Field K] [Algebra E K]

private theorem linearIndependent_over_adjoin_simple {F : IntermediateField E K} {x : K}
    (hx : Transcendental F x) {ι : Type*} {v : ι → F} (hv : LinearIndependent E v) :
    LinearIndependent E⟮x⟯ (fun i => (v i : K)) := by
  refine (LinearIndependent.iff_fractionRing (Algebra.adjoin E {x}) E⟮x⟯).mp ?_
  refine linearIndependent_of_forall_coeff_zero_ne hx.ne_zero _ fun s q hq hsum => ?_
  let p : F[X] := ∑ i ∈ s, (q i).map (algebraMap E F) * C (v i)
  have hp : aeval x p = 0 := by
    simpa only [p, map_sum, map_mul, aeval_map_algebraMap, aeval_C,
      IntermediateField.algebraMap_apply] using hsum
  have hp0 : p = 0 :=
    (transcendental_iff_injective.mp hx) (hp.trans (map_zero (aeval x)).symm)
  have hcoeff : ∑ i ∈ s, (q i).coeff 0 • v i = 0 := by
    simpa only [p, finsetSum_coeff, mul_coeff_zero, coeff_map, coeff_C_zero, coeff_zero,
      Algebra.smul_def] using congrArg (fun Q : F[X] => Q.coeff 0) hp0
  obtain ⟨i, hi, hne⟩ := hq
  exact hne (linearIndependent_iff'.mp hv s (fun j => (q j).coeff 0) hcoeff i hi)

/-- The relative algebraic closure of `E` in a finite extension of `E(x)` is finite over `E`. -/
theorem finiteDimensional_algebraicClosure_of_adjoin_simple {x : K}
    (hx : Transcendental E x) [FiniteDimensional E⟮x⟯ K] :
    FiniteDimensional E (algebraicClosure E K) := by
  let b := Module.Basis.ofVectorSpace E (algebraicClosure E K)
  have := (linearIndependent_over_adjoin_simple hx.algebraicClosure b.linearIndependent).finite
  exact Module.Finite.of_basis b

/-- A finite extension of a rational field is a function field over its full constants. -/
theorem isFunctionField_algebraicClosure {x : K}
    (hx : Transcendental E x) [FiniteDimensional E⟮x⟯ K] :
    IsFunctionField (algebraicClosure E K) K := by
  let F := algebraicClosure E K
  have hle : E⟮x⟯ ≤ (F⟮x⟯).restrictScalars E :=
    adjoin_simple_le_iff.mpr (mem_adjoin_simple_self F x)
  let : Algebra E⟮x⟯ F⟮x⟯ := (inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower E⟮x⟯ F⟮x⟯ K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  refine ⟨⟨x, hx.algebraicClosure, FiniteDimensional.right E⟮x⟯ F⟮x⟯ K⟩, ?_⟩
  intro y hy
  have hy' : y ∈ algebraicClosure F K := mem_algebraicClosure_iff.mpr hy
  rw [algebraicClosure.algebraicClosure_eq_bot] at hy'
  exact mem_bot.mp hy'

end MaximalLinearCombinations.Weil
