module

public import MaximalLinearCombinations.Main
public import Mathlib.LinearAlgebra.Projectivization.Basic

/-!
# The main theorem in the language of linear systems

Asgarli and Ghioca phrase the question in terms of linear systems of plane curves.  A linear
system `𝓛 = ⟨F₀, …, F_r⟩ ≅ ℙ^r` of plane curves of degree `d` over `k` is given by `r + 1`
linearly independent forms of degree `d`.  Its `k`-members are the curves
`a₀ F₀ + ⋯ + a_r F_r = 0` for the points `[a₀ : ⋯ : a_r]` of `ℙ^r(k)`.  Following Asgarli and
Ghioca, a member is geometrically irreducible when its defining form is irreducible over the
algebraic closure of `k` (`GeomIrreducible`); so a member such as `x³ = 0`, whose form has a
repeated factor, is not geometrically irreducible.

* `LinearSystem k d r`: a linear system of plane curves of degree `d` and projective dimension
  `r` over `k`.
* `LinearSystem.member L a`: the member of `L` at the point `a` of `ℙ^r(k)`.  It depends on the
  chosen representative of `a` only up to a nonzero scalar, which does not affect geometric
  irreducibility (`LinearSystem.geomIrreducible_member_iff`).
* `LinearSystem.IsGood L`: every `k`-member of `L` is geometrically irreducible.

The dictionary with good spaces:

* `LinearSystem.isGood_iff_isGoodSpace`: `L` is good if and only if the span of its forms is a
  good space (of dimension `r + 1`, by `LinearSystem.finrank_span`);
* `IsGoodSpace.exists_linearSystem`: every good space of dimension `r + 1` is the span of a good
  linear system of projective dimension `r`;
* `mainStatement_iff_linearSystems`: `MainStatement k d` is equivalent to the statement that the
  largest projective dimension of a good linear system of degree `d` is `maxDim d - 1`.

Consequently (`mainStatementLinearSystems`) over a finite field the largest linear system of
plane curves of degree `d ≥ 2` all of whose `k`-members are geometrically irreducible has
projective dimension `d`.  For cubics this gives the conjecture of Asgarli and Ghioca
(`asgarli_ghioca_conjecture`): there is a linear system `⟨F₀, F₁, F₂, F₃⟩ ≅ ℙ³` of plane cubics
all of whose `k`-members are geometrically irreducible.  It also gives the upper bound they deduce
from their Theorem 3: no linear system of plane cubics of projective dimension four has this
property.
-/

@[expose] public noncomputable section

open MvPolynomial
open scoped LinearAlgebra.Projectivization

namespace MaximalLinearCombinations

variable {k : Type*} [Field k]

/-- Geometric irreducibility is unchanged by a nonzero scalar. -/
theorem geomIrreducible_smul_iff {c : k} (hc : c ≠ 0) {F : MvPolynomial (Fin 3) k} :
    GeomIrreducible (c • F) ↔ GeomIrreducible F := by
  have hu : IsUnit (C (algebraMap k (AlgebraicClosure k) c) :
      MvPolynomial (Fin 3) (AlgebraicClosure k)) :=
    (isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (algebraMap _ _).injective).mpr hc)).map C
  rw [GeomIrreducible, GeomIrreducible, smul_eq_C_mul, map_mul, map_C,
    irreducible_isUnit_mul hu]

/-- A linear system `⟨F₀, …, F_r⟩ ≅ ℙ^r` of plane curves of degree `d` over `k`: `r + 1`
linearly independent forms of degree `d` in three variables. -/
structure LinearSystem (k : Type*) [Field k] (d r : ℕ) where
  /-- The forms `F₀, …, F_r` spanning the linear system. -/
  form : Fin (r + 1) → MvPolynomial (Fin 3) k
  isHomogeneous : ∀ i, (form i).IsHomogeneous d
  linearIndependent : LinearIndependent k form

namespace LinearSystem

variable {d r : ℕ} (L : LinearSystem k d r)

/-- The `k`-member `a₀ F₀ + ⋯ + a_r F_r` of `L` at the point `a = [a₀ : ⋯ : a_r]` of `ℙ^r(k)`,
computed from a chosen representative of `a`. -/
def member (a : ℙ k (Fin (r + 1) → k)) : MvPolynomial (Fin 3) k :=
  ∑ i, a.rep i • L.form i

/-- A linear system is *good* if every one of its `k`-members is geometrically irreducible. -/
def IsGood : Prop :=
  ∀ a : ℙ k (Fin (r + 1) → k), GeomIrreducible (L.member a)

/-- The `k`-vector space of forms spanned by the linear system. -/
def span : Submodule k (MvPolynomial (Fin 3) k) :=
  Submodule.span k (Set.range L.form)

theorem finrank_span : Module.finrank k L.span = r + 1 := by
  rw [span, finrank_span_eq_card L.linearIndependent, Fintype.card_fin]

theorem span_le_homogeneousSubmodule : L.span ≤ homogeneousSubmodule (Fin 3) k d :=
  Submodule.span_le.mpr <| Set.range_subset_iff.mpr fun i => L.isHomogeneous i

theorem sum_ne_zero {c : Fin (r + 1) → k} (hc : c ≠ 0) : ∑ i, c i • L.form i ≠ 0 := by
  intro h
  exact hc (funext (Fintype.linearIndependent_iff.mp L.linearIndependent c h))

/-- The member at `[c₀ : ⋯ : c_r]` is `c₀ F₀ + ⋯ + c_r F_r` up to a nonzero scalar. -/
theorem exists_smul_member_eq {c : Fin (r + 1) → k} (hc : c ≠ 0) :
    ∃ u : kˣ, (u : k) • ∑ i, c i • L.form i = L.member (Projectivization.mk k c hc) := by
  obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep k c hc
  refine ⟨u, ?_⟩
  rw [member, ← hu, Finset.smul_sum]
  simp [smul_smul, Units.smul_def]

/-- Whether a member is geometrically irreducible does not depend on the representative: the
member at `[c₀ : ⋯ : c_r]` is geometrically irreducible if and only if
`c₀ F₀ + ⋯ + c_r F_r` is. -/
theorem geomIrreducible_member_iff {c : Fin (r + 1) → k} (hc : c ≠ 0) :
    GeomIrreducible (L.member (Projectivization.mk k c hc)) ↔
      GeomIrreducible (∑ i, c i • L.form i) := by
  obtain ⟨u, hu⟩ := L.exists_smul_member_eq hc
  rw [← hu, geomIrreducible_smul_iff u.ne_zero]

/-- `L` is good if and only if `c₀ F₀ + ⋯ + c_r F_r` is geometrically irreducible for every
nonzero coefficient vector `c`. -/
theorem isGood_iff :
    L.IsGood ↔ ∀ c : Fin (r + 1) → k, c ≠ 0 → GeomIrreducible (∑ i, c i • L.form i) := by
  refine ⟨fun h c hc => (L.geomIrreducible_member_iff hc).mp (h _), fun h a => ?_⟩
  rw [← a.mk_rep]
  exact (L.geomIrreducible_member_iff a.rep_ne_zero).mpr (h _ a.rep_ne_zero)

/-- **Linear systems and good spaces.**  A linear system is good if and only if the space of
forms it spans is a good space. -/
theorem isGood_iff_isGoodSpace : L.IsGood ↔ IsGoodSpace d L.span := by
  rw [isGood_iff]
  refine ⟨fun h => ⟨L.span_le_homogeneousSubmodule, fun F hF hF0 => ?_⟩, fun h c hc => ?_⟩
  · obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp hF
    exact h c fun hc => hF0 (by simp [hc])
  · exact h.geomIrreducible
      ((Submodule.mem_span_range_iff_exists_fun k).mpr ⟨c, rfl⟩) (L.sum_ne_zero hc)

end LinearSystem

/-- Every good space of dimension `r + 1` is spanned by a good linear system of projective
dimension `r`. -/
theorem IsGoodSpace.exists_linearSystem {d r : ℕ} {W : Submodule k (MvPolynomial (Fin 3) k)}
    (hW : IsGoodSpace d W) (hr : Module.finrank k W = r + 1) :
    ∃ L : LinearSystem k d r, L.span = W ∧ L.IsGood := by
  have : Module.Finite k W := Module.finite_of_finrank_pos (by omega)
  let b := Module.finBasisOfFinrankEq k W hr
  let L : LinearSystem k d r :=
    { form := fun i => (b i : MvPolynomial (Fin 3) k)
      isHomogeneous := fun i => hW.isHomogeneous (b i).2
      linearIndependent := b.linearIndependent.map' W.subtype (Submodule.ker_subtype W) }
  have hspan : L.span = W := by
    change Submodule.span k (Set.range (W.subtype ∘ b)) = W
    rw [Set.range_comp, Submodule.span_image, b.span_eq, Submodule.map_top, Submodule.range_subtype]
  exact ⟨L, hspan, (L.isGood_iff_isGoodSpace).mpr (hspan ▸ hW)⟩

/-- The main theorem in the language of linear systems: the largest projective dimension of a
linear system of plane curves of degree `d` over `k`, all of whose `k`-members are
geometrically irreducible, is `maxDim d - 1`. -/
def MainStatementLinearSystems (k : Type*) [Field k] (d : ℕ) : Prop :=
  IsGreatest {r | ∃ L : LinearSystem k d r, L.IsGood} (maxDim d - 1)

theorem one_le_maxDim {d : ℕ} : 1 ≤ maxDim d := by
  unfold maxDim
  split_ifs <;> omega

/-- **The two formulations agree**: the statement about good spaces is equivalent to the
statement about linear systems. -/
theorem mainStatement_iff_linearSystems {d : ℕ} :
    MainStatement k d ↔ MainStatementLinearSystems k d := by
  have h1 : 1 ≤ maxDim d := one_le_maxDim
  obtain ⟨m, hm⟩ : ∃ m, maxDim d = m + 1 := ⟨maxDim d - 1, by omega⟩
  rw [mainStatement_iff, MainStatementLinearSystems, hm, Nat.add_sub_cancel]
  constructor
  · rintro ⟨⟨W, hW, hWr⟩, hle⟩
    refine ⟨hW.exists_linearSystem hWr |>.imp fun L hL => hL.2, ?_⟩
    rintro r ⟨L, hL⟩
    have := hle _ ((L.isGood_iff_isGoodSpace).mp hL)
    rw [L.finrank_span] at this
    omega
  · rintro ⟨⟨L, hL⟩, hle⟩
    refine ⟨⟨L.span, (L.isGood_iff_isGoodSpace).mp hL, L.finrank_span⟩, fun W hW => ?_⟩
    rcases hn : Module.finrank k W with _ | r
    · omega
    · obtain ⟨L', -, hL'⟩ := hW.exists_linearSystem hn
      have := hle ⟨L', hL'⟩
      omega

/-- **The main theorem for linear systems**: over a finite field `k`, the largest projective
dimension of a linear system of plane curves of degree `d ≥ 1` all of whose `k`-members are
geometrically irreducible is `2` for `d = 1` and `d` for `d ≥ 2`. -/
theorem mainStatementLinearSystems (k : Type*) [Field k] [Finite k] {d : ℕ} (hd : 1 ≤ d) :
    MainStatementLinearSystems k d :=
  mainStatement_iff_linearSystems.mp (mainStatement k hd)

/-- **The conjecture of Asgarli and Ghioca** (arXiv:2407.18104, Conjecture 4): over every
finite field `k` there is a linear system `⟨F₀, F₁, F₂, F₃⟩ ≅ ℙ³` of plane cubics all of whose
`k`-members are geometrically irreducible.  The second part is the upper bound they deduce from
their Theorem 3 (Asgarli, Ghioca and Reichstein, irreducibility over `k`): no linear system of
plane cubics of projective dimension four has this property.  So the answer to their
Question 1 for geometric irreducibility of plane cubics is exactly three. -/
theorem asgarli_ghioca_conjecture (k : Type*) [Field k] [Finite k] :
    (∃ L : LinearSystem k 3 3, L.IsGood) ∧ ∀ r, (∃ L : LinearSystem k 3 r, L.IsGood) → r ≤ 3 :=
  let h := mainStatementLinearSystems k (d := 3) (by norm_num)
  ⟨h.1, fun _ hr => h.2 hr⟩

/-- The conjecture of Asgarli and Ghioca, stated without the language of linear systems: there
are four linearly independent cubic forms `F₀, F₁, F₂, F₃` over `k` such that
`a₀ F₀ + a₁ F₁ + a₂ F₂ + a₃ F₃` is irreducible over the algebraic closure of `k` for every
nonzero `(a₀, a₁, a₂, a₃) ∈ k⁴`. -/
theorem asgarli_ghioca_conjecture' (k : Type*) [Field k] [Finite k] :
    ∃ F : Fin 4 → MvPolynomial (Fin 3) k, (∀ i, (F i).IsHomogeneous 3) ∧ LinearIndependent k F ∧
      ∀ a : Fin 4 → k, a ≠ 0 → GeomIrreducible (∑ i, a i • F i) := by
  obtain ⟨L, hL⟩ := (asgarli_ghioca_conjecture k).1
  exact ⟨L.form, L.isHomogeneous, L.linearIndependent, L.isGood_iff.mp hL⟩

end MaximalLinearCombinations
