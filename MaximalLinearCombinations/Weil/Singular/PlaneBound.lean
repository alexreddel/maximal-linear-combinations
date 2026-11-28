module

public import MaximalLinearCombinations.Weil.Singular.FunctionField
public import MaximalLinearCombinations.Weil.Singular.LargeDegree
public import MaximalLinearCombinations.Weil.Singular.PointBound
public import MaximalLinearCombinations.Weil.Singular.ProjectedRiemannInequality
public import MaximalLinearCombinations.Weil.Singular.Projection
public import MaximalLinearCombinations.Weil.Singular.SmallDegree

/-!
# The point bound for plane curves

Let `F` be a geometrically irreducible form of degree `m` over `k` and `E` a finite extension of
`k` with `Q` elements. Degrees `m ≤ 2` and the range `Q ≤ m` are handled directly. Otherwise the
affine equation `f` of `F` is geometrically irreducible of degree `m < Q`, and a linear change of
coordinates makes it a separating projection. Its function field then satisfies Riemann's
inequality with a parameter `γ` such that `2 γ + S ≤ (m - 1) (m - 2)`, where `S` is the number of
singular affine points. The nonsingular affine points give distinct places of degree one, so the
Weil bound gives the estimate `Q + 1 + (m - 1) (m - 2) √Q`.
-/

@[expose] public section

open MvPolynomial

namespace MaximalLinearCombinations

open Weil Weil.Singular

/-- **The point bound for plane curves** in the form of Aubry and Perret. -/
theorem pointBound (k : Type*) [Field k] : PointBound k := by
  intro E _ _ _ F m s hF hI hs
  by_cases hm : m ≤ 2
  · exact pointBound_of_degree_le_two hm hF hI
  by_cases hq : Fintype.card E ≤ m
  · exact pointBound_of_card_le_degree (by omega) hq hF hI hs
  let f := dehomogenize E (map (algebraMap k E) F)
  rcases dehomogenize_geomIrreducible_or_isUnit (E := E) hF hI with hu | ⟨hfI, hfm⟩
  · -- `F` is a multiple of the line at infinity, so it has no affine zeros.
    have : IsEmpty {p : E × E // aeval ![p.1, p.2, 1] F = 0} :=
      ⟨fun p => (hu.map (eval ![p.val.1, p.val.2])).ne_zero
        ((eval_dehomogenize_map F p.val).trans p.property)⟩
    simp
  -- Change coordinates so that `f` becomes a separating projection `f'`.
  have hfirr := irreducible_of_irreducible_map _ hfI
  obtain ⟨t, hf'deg, hdegree, hlead, hderiv⟩ := exists_affineProjection hfirr.ne_zero
    (by rw [hfm]; omega) (exists_pderiv_ne_zero_of_irreducible hfirr)
  let f' := affineProjection t f
  have hf'I : Irreducible (map (algebraMap E (AlgebraicClosure E)) f') :=
    irreducible_map_affineProjection t hfI
  have hf'm : f'.totalDegree = m := hf'deg.trans hfm
  have : IsDomain (AffineCoordinateRing f') :=
    AffineCoordinateRing.isDomain_of_irreducible (irreducible_of_irreducible_map _ hf'I)
  obtain ⟨γ, hRR, hsing⟩ := planeRiemannInequality_of_projection hf'I (by omega)
    (hdegree.trans hf'deg.symm) hlead hderiv
  -- Transport the zeros of `F` to the affine points of `f'`.
  let e : {p : E × E // aeval ![p.1, p.2, 1] F = 0} ≃ AffinePoint f' :=
    Equiv.subtypeEquiv (affineProjectionPoint t).symm fun p => by
      rw [eval_affineProjection, Equiv.apply_symm_apply, eval_dehomogenize_map]
  let bad : Set {p : E × E // aeval ![p.1, p.2, 1] F = 0} := {p | ¬ (e p).IsNonsingular}
  let good : (badᶜ : Set _) ↪ {p : AffinePoint f' // p.IsNonsingular} :=
    ⟨fun p => ⟨e p, not_not.mp p.property⟩,
      fun _ _ h => Subtype.ext (e.injective (congrArg Subtype.val h))⟩
  have hbad : bad.ncard = Nat.card {p : AffinePoint f' // ¬ p.IsNonsingular} := by
    rw [← Nat.card_coe_set_eq]
    exact Nat.card_congr (e.subtypeEquiv fun _ => Iff.rfl)
  rw [← hf'm]
  exact card_le_of_embedding_degreeOnePlaces (isFunctionField_affineFractionRing hf'I) hRR bad
    (good.trans AffinePoint.nonsingularDegreeOnePlacesEmbedding) (hbad ▸ hsing) hs

end MaximalLinearCombinations
