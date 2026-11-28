module

public import MaximalLinearCombinations.Defs
public import MaximalLinearCombinations.HighDegree.FormCount
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Counting the points on geometrically irreducible curves over the base field

`PointBound k` is the Hasse–Weil bound for plane curves in the form of Aubry and Perret: a
geometrically irreducible form `F` of degree `m` over `k` has at most
`Q + 1 + (m - 1) (m - 2) √Q` zeros `(a, b, 1)` with coordinates in a finite extension `E` of `k`
with `Q` elements.  To avoid square roots it is stated for every natural number `s` with
`Q ≤ s²` in place of `√Q`.  It is proved as `pointBound` in `Weil/Singular/PlaneBound.lean`.

Given this bound, the points `(a, b, 1)` of `E` lying on some geometrically irreducible form of
degree `m` over `k` number at most `#(irrForms k m) (Q + 1 + (m - 1) (m - 2) s) / (q - 1)`, where
`irrForms k m` is the set of such forms: each point lies on the `q - 1` nonzero multiples of a
form.  These are the forbidden curves defined over the base field.
-/

@[expose] public section

open MvPolynomial Finset

namespace MaximalLinearCombinations

/-- **The Hasse–Weil point bound for plane curves** (Aubry–Perret): a geometrically irreducible
form of degree `m` over `k` has at most `Q + 1 + (m - 1) (m - 2) s` zeros `(a, b, 1)` over an
extension with `Q ≤ s²` elements.  Proved as `pointBound`. -/
def PointBound (k : Type*) [Field k] : Prop :=
  ∀ (E : Type) [Field E] [Algebra k E] [Fintype E] (F : MvPolynomial (Fin 3) k) (m s : ℕ),
    F.IsHomogeneous m → GeomIrreducible F → Fintype.card E ≤ s ^ 2 →
      Nat.card {p : E × E // aeval ![p.1, p.2, 1] F = 0} ≤
        Fintype.card E + 1 + (m - 1) * (m - 2) * s

variable (k : Type*) [Field k] [Fintype k] {E : Type} [Field E] [Algebra k E] [Fintype E]

open Classical in
/-- The geometrically irreducible forms of degree `m` over `k`. -/
noncomputable def irrForms (m : ℕ) : Finset (MvPolynomial (Fin 3) k) :=
  (formsOver m (Finset.univ : Finset k)).filter fun F => F.IsHomogeneous m ∧ GeomIrreducible F

open Classical in
/-- The points `(a, b, 1)` of `E` lying on a geometrically irreducible form of degree `m` over
`k`. -/
noncomputable def badIrr (m : ℕ) : Finset (E × E) :=
  Finset.univ.filter fun p => ∃ F : MvPolynomial (Fin 3) k,
    F.IsHomogeneous m ∧ GeomIrreducible F ∧ aeval ![p.1, p.2, 1] F = 0

variable {k}

theorem mem_irrForms {m : ℕ} {F : MvPolynomial (Fin 3) k} :
    F ∈ irrForms k m ↔ F.IsHomogeneous m ∧ GeomIrreducible F := by
  classical
  rw [irrForms, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨mem_formsOver h.1 fun _ => Finset.mem_univ _, h⟩⟩

/-- There are fewer geometrically irreducible forms of degree `m` than forms of degree `m`. -/
theorem card_irrForms_add_one_le (m : ℕ) :
    (irrForms k m).card + 1 ≤ Fintype.card k ^ (m + 2).choose 2 := by
  classical
  have h0 : (0 : MvPolynomial (Fin 3) k) ∈ formsOver m (Finset.univ : Finset k) :=
    mem_formsOver (isHomogeneous_zero _ _ _) fun _ => Finset.mem_univ _
  have hsub : irrForms k m ⊆ (formsOver m (Finset.univ : Finset k)).erase 0 := fun F hF =>
    Finset.mem_erase.mpr ⟨(mem_irrForms.mp hF).2.ne_zero, (Finset.mem_filter.mp hF).1⟩
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem h0] at h1
  have h2 := card_formsOver_le m (Finset.univ : Finset k)
  rw [Finset.card_univ] at h2
  have h3 : 0 < (formsOver m (Finset.univ : Finset k)).card := Finset.card_pos.mpr ⟨0, h0⟩
  omega

/-- **The count for geometrically irreducible forms over `k`**, given the point bound. -/
theorem card_badIrr_mul_le (hHW : PointBound k) (m : ℕ) {s : ℕ} (hs : Fintype.card E ≤ s ^ 2) :
    (badIrr k m : Finset (E × E)).card * (Fintype.card k - 1) ≤
      (irrForms k m).card * (Fintype.card E + 1 + (m - 1) * (m - 2) * s) := by
  classical
  refine Finset.card_mul_le_card_mul (fun (p : E × E) (F : MvPolynomial (Fin 3) k) =>
    aeval ![p.1, p.2, 1] F = 0) (fun p hp => ?_) (fun F hF => ?_)
  · obtain ⟨F₀, hF₀h, hF₀irr, hF₀p⟩ := (Finset.mem_filter.mp hp).2
    rw [← Fintype.card_units, ← Finset.card_univ]
    refine Finset.card_le_card_of_injOn (fun u : kˣ => C (u : k) * F₀) (fun u _ => ?_)
      (fun u _ v _ h => ?_)
    · refine Finset.mem_filter.mpr ⟨mem_irrForms.mpr ⟨hF₀h.C_mul _, ?_⟩, ?_⟩
      · rw [GeomIrreducible, map_mul, map_C]
        exact (irreducible_isUnit_mul ((u.isUnit.map (algebraMap k _)).map C)).mpr hF₀irr
      · change aeval ![p.1, p.2, 1] (C (u : k) * F₀) = 0
        rw [map_mul, hF₀p, mul_zero]
    · exact Units.ext (C_injective _ _ (mul_right_cancel₀ hF₀irr.ne_zero h))
  · obtain ⟨hFh, hFirr⟩ := mem_irrForms.mp hF
    have hbound := hHW E F m s hFh hFirr hs
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hbound
    refine le_trans (Finset.card_le_card fun p hp => ?_) hbound
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩

end MaximalLinearCombinations
