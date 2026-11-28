module

public import MaximalLinearCombinations.Evaluation
public import MaximalLinearCombinations.HighDegree.Reduction
public import MaximalLinearCombinations.UpperBound

/-!
# A good point suffices

Let `d ≥ 2` and let `P` be a point with coordinates in an
extension `E` of the finite field `k` of degree `d (d + 1) / 2`.  Call `P` *good* if

* no geometrically irreducible form over `k` of degree less than `d` vanishes at `P`, and
* for every `g ≥ 2` dividing the degree of `E` and every `e ≥ 1` with `g e ≤ d`, no nonzero form
  of degree `e` with coefficients in the subfield of `E` with `q ^ g` elements vanishes at `P`.

Then the forms of degree `d` over `k` through `P` form a good space of dimension `d + 1`.

The two conditions say that `P` avoids the *forbidden curves*.  By
`geomIrreducible_or_lower_or_subfield` they imply, by induction on the degree, that no nonzero
form over `k` of degree less than `d` passes through `P`, and then that every nonzero form of
degree `d` through `P` is geometrically irreducible.
-/

@[expose] public section

open MvPolynomial

namespace MaximalLinearCombinations

variable (k : Type*) [Field k] {E : Type*} [Field E] [Algebra k E]

/-- A point avoiding the forbidden curves of degree `d`. -/
structure IsGoodPoint (d : ℕ) (P : Fin 3 → E) : Prop where
  /-- No geometrically irreducible form over `k` of degree less than `d` vanishes at `P`. -/
  irr : ∀ m, 0 < m → m < d → ∀ F : MvPolynomial (Fin 3) k, F.IsHomogeneous m →
    GeomIrreducible F → aeval P F ≠ 0
  /-- No nonzero form of degree `e` over the subfield with `q ^ g` elements vanishes at `P`, when
  `g ≥ 2` divides the degree of `E` and `g e ≤ d`. -/
  sub : ∀ g e, 2 ≤ g → g ∣ Module.finrank k E → 0 < e → g * e ≤ d →
    ∀ H : MvPolynomial (Fin 3) E, H ≠ 0 → H.IsHomogeneous e → IsFrobFixed k g H → eval P H ≠ 0

/-- There is a good point for degree `d` over `k`: a point with coordinates in an extension of
degree `d (d + 1) / 2` that avoids the forbidden curves. -/
def ExistsGoodPoint (k : Type*) [Field k] (d : ℕ) : Prop :=
  ∃ (E : Type) (_ : Field E) (_ : Algebra k E) (_ : FiniteDimensional k E) (P : Fin 3 → E),
    Module.finrank k E = (d + 1).choose 2 ∧ IsGoodPoint k d P

variable {k} [Finite k] [FiniteDimensional k E]

/-- No nonzero form over `k` of degree less than `d` passes through a good point. -/
theorem IsGoodPoint.aeval_ne_zero {d : ℕ} {P : Fin 3 → E} (hP : IsGoodPoint k d P) :
    ∀ m, 0 < m → m < d → ∀ F : MvPolynomial (Fin 3) k, F.IsHomogeneous m → F ≠ 0 →
      aeval P F ≠ 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm0 hmd F hF hF0 hFP
    rcases geomIrreducible_or_lower_or_subfield hF hF0 hm0.ne' hFP with
      h | ⟨e, he0, hem, G', hG'0, hG'h, hG'P⟩ | ⟨g, e, hg, hgn, he0, hge, H, hH0, hHh, hHfix, hHP⟩
    · exact hP.irr m hm0 hmd F hF h hFP
    · exact ih e hem he0 (hem.trans hmd) G' hG'h hG'0 hG'P
    · exact hP.sub g e hg hgn he0 (hge.trans hmd.le) H hH0 hHh hHfix hHP

/-- **A good point suffices.** If a good point of degree `d (d + 1) / 2` exists, the main
statement holds in degree `d`. -/
theorem mainStatement_of_isGoodPoint {d : ℕ} (hd : 2 ≤ d)
    (hn : Module.finrank k E = (d + 1).choose 2) {P : Fin 3 → E} (hP : IsGoodPoint k d P) :
    MainStatement k d := by
  let φ : MvPolynomial (Fin 3) k →ₗ[k] E := (aeval P : MvPolynomial (Fin 3) k →ₐ[k] E).toLinearMap
  let W : Submodule k (MvPolynomial (Fin 3) k) :=
    homogeneousSubmodule (Fin 3) k d ⊓ LinearMap.ker φ
  have hW : IsGoodSpace d W := ⟨inf_le_left, fun F hF hF0 => by
    have hFP : aeval P F = 0 := hF.2
    rcases geomIrreducible_or_lower_or_subfield hF.1 hF0 (by omega) hFP with
      h | ⟨e, he0, hem, G', hG'0, hG'h, hG'P⟩ | ⟨g, e, hg, hgn, he0, hge, H, hH0, hHh, hHfix, hHP⟩
    · exact h
    · exact absurd hG'P (hP.aeval_ne_zero e he0 hem G' hG'h hG'0)
    · exact absurd hHP (hP.sub g e hg hgn he0 hge H hH0 hHh hHfix)⟩
  refine mainStatement_iff.mpr ⟨⟨W, hW, ?_⟩, fun W' hW' => hW'.finrank_le_maxDim (by omega)⟩
  have h1 : (d + 2).choose 2 ≤ Module.finrank k W + Module.finrank k E :=
    finrank_homogeneousSubmodule_inf_ker_ge d φ
  have h2 : Module.finrank k W ≤ d + 1 := hW.finrank_le hd
  have h3 : (d + 2).choose 2 = (d + 1).choose 2 + (d + 1) := by
    rw [Nat.choose_succ_succ' (d + 1) 1, Nat.choose_one_right, add_comm]
  rw [maxDim_of_two_le hd]
  omega

end MaximalLinearCombinations
