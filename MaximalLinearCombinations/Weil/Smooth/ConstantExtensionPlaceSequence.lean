module

public import MaximalLinearCombinations.Weil.Smooth.ConstantExtensionPlaceCount
public import MaximalLinearCombinations.Weil.Smooth.ConstantExtensionPlaceFiber
public import MaximalLinearCombinations.Weil.Smooth.ConstantExtensionTower
public import MaximalLinearCombinations.Weil.Smooth.FiniteExtensionDegree
public import MaximalLinearCombinations.Weil.Smooth.PlaceRestriction
public import MaximalLinearCombinations.Weil.Smooth.ZetaUpperBound

/-!
# The weighted point-count sequence after extending constants

Degree-one places of the extended function field are counted fiberwise over
the original field. Comparing a second extension with the direct extension
identifies the whole point-count sequence on the new field.
-/

@[expose] public section

open scoped TensorProduct

namespace MaximalLinearCombinations.Weil

attribute [local instance] Algebra.TensorProduct.rightAlgebra

variable {E F K : Type*} [Field E] [Field F] [Field K] [Algebra E K] [Algebra E F]
  [Finite E] [FiniteDimensional E F]

/-- The number of degree-one places after a constant extension of degree `d`
is `N_d`, the weighted count of places of degree dividing `d`. -/
theorem ncard_degreeOnePlaces_constantExtension_eq_placeSum (hK : IsFunctionField E K) :
    letI := hK.constantExtensionField (E' := F)
    (degreeOnePlaces F (F ⊗[E] K)).ncard =
      placeSum (Place.deg (E := E) (K := K)) (Module.finrank E F) := by
  classical
  let _ := hK.constantExtensionField (E' := F)
  let L := F ⊗[E] K
  have : FiniteDimensional K L :=
    Module.Finite.equiv (Algebra.TensorProduct.commRight E K F).toLinearEquiv
  let r : degreeOnePlaces F L → Place E K := fun Q => (Q.val.restrictConstants E).restrict hK
  let e (P : Place E K) : {Q : degreeOnePlaces F L // r Q = P} ≃ DegreeOnePlacesOver P F L :=
    { toFun Q := ⟨Q.val.val, Q.val.prop, fun x =>
        ((Q.val.val.restrictConstants E).restrict_v_le_one_iff hK x).symm.trans
          (Iff.of_eq (congrArg (fun R : Place E K => R.v x ≤ 1) Q.prop))⟩
      invFun Q := ⟨⟨Q.val, Q.prop.1⟩,
        ((Q.val.restrictConstants E).eq_restrict_of_v_le_one_iff hK P
          (fun x => (Q.prop.2 x).symm)).symm⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  have hF (P : Place E K) := constantExtensionFiberCard (E' := F) hK P
  have hd : 0 < Module.finrank E F := Module.finrank_pos
  obtain ⟨h, hsum⟩ := ncard_degreeOnePlaces_eq_sum_deg_dvd_of_fibers hK hd r
    (fun P => by
      let _ := (hF P).1
      exact Finite.of_equiv _ (e P).symm)
    (fun P => (Nat.card_congr (e P)).trans (hF P).2)
  exact hsum.trans (placeSum_eq_sum_deg_dvd Place.deg hd.ne' h).symm

/-- The point-count sequence after a degree-`d` extension of constants is the
subsequence of the original point counts indexed by positive multiples of `d`. -/
theorem placeSum_constantExtension (hK : IsFunctionField E K) [Finite F] {n : ℕ} (hn : 0 < n) :
    letI := hK.constantExtensionField (E' := F)
    placeSum (Place.deg (E := F) (K := F ⊗[E] K)) n =
      placeSum (Place.deg (E := E) (K := K)) (Module.finrank E F * n) := by
  let _ := hK.constantExtensionField (E' := F)
  let hK' := hK.constantExtension (E' := F)
  obtain ⟨G, _, _, _, hFG⟩ := exists_finiteExtension_finrank F n hn
  let _ : Algebra E G := ((algebraMap F G).comp (algebraMap E F)).toAlgebra
  let _ : IsScalarTower E F G := IsScalarTower.of_algebraMap_eq' rfl
  have : FiniteDimensional F G := Module.Finite.of_finite
  have : FiniteDimensional E G := FiniteDimensional.trans E F G
  let _ := hK'.constantExtensionField (E' := G)
  let _ := hK.constantExtensionField (E' := G)
  have hEG : Module.finrank E G = Module.finrank E F * n := by
    rw [← Module.finrank_mul_finrank E F G, hFG]
  calc
    _ = (degreeOnePlaces G (G ⊗[F] (F ⊗[E] K))).ncard := by
      rw [← hFG]
      exact (ncard_degreeOnePlaces_constantExtension_eq_placeSum (F := G) hK').symm
    _ = (degreeOnePlaces G (G ⊗[E] K)).ncard :=
      ncard_degreeOnePlaces_constantExtension_tower (F := F) (G := G) hK
    _ = _ := by
      rw [← hEG]
      exact ncard_degreeOnePlaces_constantExtension_eq_placeSum (F := G) hK

/-- A lower point-count estimate over an extension of constants yields the
estimate required for the original function field. -/
theorem placeCountLowerBound_of_constantExtension [Fintype E] [Fintype F]
    (hK : IsFunctionField E K)
    (h : letI := hK.constantExtensionField (E' := F)
      PlaceCountLowerBound F (F ⊗[E] K)) :
    PlaceCountLowerBound E K :=
  placeCountLowerBound_of_constantExtension_of_count_eq hK
    (fun _ hn => placeSum_constantExtension (F := F) hK hn) h

end MaximalLinearCombinations.Weil
