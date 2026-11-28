module

public import MaximalLinearCombinations.Weil.Smooth.FullConstants
public import MaximalLinearCombinations.Weil.Smooth.SeparatingVariable
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# A finite Galois cover over the full constants

For a separating parameter `x`, take the normal closure of `K / E(x)` inside an
algebraic closure of `K`. Its full constant field is finite over `E`, and
the normal closure is still finite Galois over the rational field generated
by the image of `x` over those full constants.
-/

@[expose] public section

open IntermediateField

namespace MaximalLinearCombinations.Weil

variable (E : Type*) [Field E] {K : Type*} [Field K] [Algebra E K]

/-- The normal closure of `K / E(x)` in an algebraic closure of `K`. -/
noncomputable abbrev FunctionFieldNormalClosure (x : K) :=
  ↥(normalClosure E⟮x⟯ K (AlgebraicClosure K))

/-- The original function field embeds in the normal closure over the original constants. -/
theorem isScalarTower_functionFieldNormalClosure (x : K) :
    IsScalarTower E K (FunctionFieldNormalClosure E x) := by
  refine IsScalarTower.of_algebraMap_eq fun a => Subtype.ext ?_
  exact IsScalarTower.algebraMap_apply E K (AlgebraicClosure K) a

private theorem normalClosure_fieldRange (x : K) :
    (IsScalarTower.toAlgHom E E⟮x⟯ (FunctionFieldNormalClosure E x)).fieldRange =
      E⟮algebraMap K (FunctionFieldNormalClosure E x) x⟯ := by
  let L := FunctionFieldNormalClosure E x
  have := isScalarTower_functionFieldNormalClosure E x
  let f := IsScalarTower.toAlgHom E K L
  have heq : IsScalarTower.toAlgHom E E⟮x⟯ L = f.comp E⟮x⟯.val := by
    apply AlgHom.ext
    intro a
    change algebraMap E⟮x⟯ L a = algebraMap K L (a : K)
    exact IsScalarTower.algebraMap_apply E⟮x⟯ K L a
  rw [heq, ← AlgHom.map_fieldRange, IntermediateField.fieldRange_val, adjoin_map,
    Set.image_singleton]
  rfl

private noncomputable def normalClosure_rationalMap (x : K)
    (S : IntermediateField E (FunctionFieldNormalClosure E x))
    (hx : algebraMap K (FunctionFieldNormalClosure E x) x ∈ S) :
    E⟮x⟯ →+* S :=
  (algebraMap E⟮x⟯ (FunctionFieldNormalClosure E x)).codRestrict S.toSubring (fun a => by
    apply (adjoin_simple_le_iff.mpr hx)
    rw [← normalClosure_fieldRange]
    exact ⟨a, rfl⟩)

/-- A separating variable gives a finite Galois cover over the rational field in that
variable over the full constants of the cover. -/
theorem normalClosure_over_fullConstants {x : K} (hx : Transcendental E x)
    [FiniteDimensional E⟮x⟯ K] [Algebra.IsSeparable E⟮x⟯ K] :
    let L := FunctionFieldNormalClosure E x
    let E₀ := algebraicClosure E L
    let y := algebraMap K L x
    FiniteDimensional K L ∧ FiniteDimensional E E₀ ∧ IsFunctionField E₀ L ∧
      Transcendental E₀ y ∧ FiniteDimensional E₀⟮y⟯ L ∧ IsGalois E₀⟮y⟯ L := by
  let L := FunctionFieldNormalClosure E x
  let E₀ := algebraicClosure E L
  let y := algebraMap K L x
  have := isScalarTower_functionFieldNormalClosure E x
  have hy : Transcendental E y := (transcendental_algebraMap_iff (algebraMap K L).injective).mpr hx
  let : Algebra E⟮x⟯ E⟮y⟯ :=
    (normalClosure_rationalMap E x E⟮y⟯ (mem_adjoin_simple_self E y)).toAlgebra
  have : IsScalarTower E⟮x⟯ E⟮y⟯ L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FiniteDimensional E⟮x⟯ L := normalClosure.is_finiteDimensional _ _ _
  have : FiniteDimensional E⟮y⟯ L := FiniteDimensional.right E⟮x⟯ E⟮y⟯ L
  let : Algebra E⟮x⟯ E₀⟮y⟯ :=
    (normalClosure_rationalMap E x (E₀⟮y⟯.restrictScalars E)
      (mem_adjoin_simple_self E₀ y)).toAlgebra
  have : IsScalarTower E⟮x⟯ E₀⟮y⟯ L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have halg : Algebra.IsAlgebraic E⟮x⟯ (AlgebraicClosure K) :=
    Algebra.IsAlgebraic.trans E⟮x⟯ K (AlgebraicClosure K)
  have : Normal E⟮x⟯ (AlgebraicClosure K) :=
    normal_iff.mpr fun z => ⟨(halg.isAlgebraic z).isIntegral, IsAlgClosed.splits _⟩
  have : IsGalois E⟮x⟯ L := IsGalois.normalClosure_of_isSeparable _ _ _
  exact ⟨FiniteDimensional.right E⟮x⟯ K L,
    finiteDimensional_algebraicClosure_of_adjoin_simple hy,
    isFunctionField_algebraicClosure hy, hy.algebraicClosure,
    FiniteDimensional.right E⟮x⟯ E₀⟮y⟯ L, IsGalois.tower_top_of_isGalois E⟮x⟯ E₀⟮y⟯ L⟩

/-- Every function field over perfect constants admits a finite Galois cover of a
rational function field over the full constants of the cover. -/
theorem IsFunctionField.exists_normalCover [PerfectField E] (hK : IsFunctionField E K) :
    ∃ x : K, Transcendental E x ∧
      let L := FunctionFieldNormalClosure E x
      let E₀ := algebraicClosure E L
      let y := algebraMap K L x
      FiniteDimensional K L ∧ FiniteDimensional E E₀ ∧ IsFunctionField E₀ L ∧
        Transcendental E₀ y ∧ FiniteDimensional E₀⟮y⟯ L ∧ IsGalois E₀⟮y⟯ L := by
  obtain ⟨x, hx, hfinite, hseparable⟩ := hK.exists_separating_transcendental
  exact ⟨x, hx, normalClosure_over_fullConstants E hx⟩

end MaximalLinearCombinations.Weil
