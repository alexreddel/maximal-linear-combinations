module

public import MaximalLinearCombinations.Weil.Smooth.ConstantExtensionPlaceSequence
public import MaximalLinearCombinations.Weil.Smooth.ConstantExtensionRange
public import MaximalLinearCombinations.Weil.Smooth.CoverQuotientWeight
public import MaximalLinearCombinations.Weil.Smooth.CoverRationalWeight
public import MaximalLinearCombinations.Weil.Smooth.CoverWithRationalPlace
public import MaximalLinearCombinations.Weil.Smooth.PlaceWeightTransport
public import MaximalLinearCombinations.Weil.Smooth.TwistedPlaceLower
public import MaximalLinearCombinations.Weil.Smooth.WeilFromLowerBound

/-!
# The Weil bound

This file proves the lower half of the point-count estimate and with it the Weil bound.

Let `L/F(y)` be a finite Galois cover with a place of degree one, `G = Gal(L/F(y))`, and
`M` an intermediate function field with `H = Gal(L/M)`.  The weighted twisted counts satisfy

* `|G| (q ^ r - R) ≤ ∑_{g ∈ G} twistedWeight g r` (`exists_galois_twistedWeight_sum_ge_of_cover`),
* `∑_{h ∈ H} twistedWeight h r ≤ |H| · N_r(M) + X`
  (`exists_twistedWeight_fixingSubgroup_le_of_cover`),

with `R`, `X` independent of `r`.  Together they give `PlaceCountLowerBound F M`.  Every function
field becomes such an `M` after a finite constant extension, which gives the lower estimate in
general (`placeCountLowerBound`).  With the upper half and the zeta function
(`weilBound_of_placeCountLowerBound`) this proves `WeilBound` (`weilBound`).
-/

@[expose] public section

open IntermediateField

namespace MaximalLinearCombinations.Weil

/-- Every automorphism of `L` over `F(y)` fixes `y`. -/
theorem algEquiv_adjoin_apply_self {F L : Type*} [Field F] [Field L] [Algebra F L] (y : L)
    (g : L ≃ₐ[F⟮y⟯] L) : g y = y :=
  g.commutes (⟨y, mem_adjoin_simple_self F y⟩ : F⟮y⟯)

/-- **The lower estimate on a Galois cover.** If `L/F(y)` is Galois and `L` has a place of degree
one, every intermediate function field `M` satisfies the lower estimate. -/
theorem placeCountLowerBound_of_marked_cover
    {F L : Type} [Field F] [Fintype F] [Field L] [Algebra F L] (hL : IsFunctionField F L)
    {y : L} (hy : Transcendental F y) [FiniteDimensional F⟮y⟯ L] [IsGalois F⟮y⟯ L]
    {P₀ : Place F L} (hP₀ : P₀.deg = 1) (M : IntermediateField F⟮y⟯ L)
    (hM : IsFunctionField F M) : PlaceCountLowerBound F M := by
  classical
  let _ : Fintype (L ≃ₐ[F⟮y⟯] L) := Fintype.ofFinite _
  let _ : Fintype M.fixingSubgroup := Fintype.ofFinite _
  obtain ⟨R, hR⟩ := exists_galois_twistedWeight_sum_ge_of_cover hL hy
  obtain ⟨X, hX⟩ := exists_twistedWeight_fixingSubgroup_le_of_cover hy M hM hL
  exact placeCountLowerBound_of_twisted_weights (M := M) hL hP₀ hy M.fixingSubgroup
    (fun g => g.restrictScalars F) (fun g => algEquiv_adjoin_apply_self y g)
    (fun r hr => by convert hR r hr) (fun r hr => by convert hX r hr)

/-- A lower estimate for the copy of the extended field inside the cover gives
the lower estimate for the original function field. -/
theorem placeCountLowerBound_of_constantExtensionIntermediateField
    {E F K L : Type*} [Field E] [Fintype E] [Field F] [Fintype F]
    [Field K] [Field L] [Algebra E K] [Algebra E F] [Algebra E L] [Algebra F L]
    [IsScalarTower E F L] [FiniteDimensional E F]
    (hK : IsFunctionField E K) (j : K →ₐ[E] L) (x : K)
    (h : PlaceCountLowerBound F (hK.constantExtensionIntermediateField (E' := F) j x)) :
    PlaceCountLowerBound E K := by
  let _ := hK.constantExtensionField (E' := F)
  change PlaceCountLowerBound F (hK.constantExtensionRange (E' := F) j) at h
  exact placeCountLowerBound_of_constantExtension hK
    ((placeCountLowerBound_iff_algEquiv (hK.constantExtensionRangeEquiv j)).mpr h)

/-- **The lower half of the point-count estimate** for every function field over a finite
field.  We pass to a marked Galois cover of a rational subfield after a finite constant
extension. -/
theorem placeCountLowerBound {E K : Type} [Field E] [Fintype E] [Field K] [Algebra E K]
    (hK : IsFunctionField E K) : PlaceCountLowerBound E K := by
  obtain ⟨F, L, _, _, _, _, _, _, _, _, j, x, hL, hy, hfinite, hGalois, ⟨P⟩⟩ :=
    hK.exists_normalCover_with_degreeOnePlace
  let _ := Fintype.ofFinite F
  let _ : FiniteDimensional F⟮j x⟯ L := hfinite
  let _ : IsGalois F⟮j x⟯ L := hGalois
  exact placeCountLowerBound_of_constantExtensionIntermediateField hK j x
    (placeCountLowerBound_of_marked_cover hL hy P.prop _
      (hK.constantExtensionRange_isFunctionField j))

/-- **The Weil bound** for function fields of one variable over a finite field. -/
theorem weilBound : WeilBound :=
  weilBound_of_placeCountLowerBound fun _ _ _ _ _ _ hK _ => placeCountLowerBound hK

end MaximalLinearCombinations.Weil
