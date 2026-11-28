module

public import MaximalLinearCombinations.Weil.Smooth.RationalPlace
public import MaximalLinearCombinations.Weil.Smooth.PowerIndependence
public import MaximalLinearCombinations.Weil.Smooth.RiemannRochSpace
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Bases with distinct orders at a place of degree one

Elements of `K` that are nonzero and have pairwise distinct orders at a place `P` are linearly
independent over `E`.  If `P` has degree one, the converse direction also holds in the strongest
form: for a finite-dimensional `E`-subspace `V ⊆ K` (for instance a Riemann–Roch space `L(A)`), the
set of orders `ord_P x` of nonzero `x ∈ V` has exactly `dim V` elements, and choosing one element
of each order gives a basis of `V`.

The reason is that at a place of degree one, two elements of the same order `n` differ, after
scaling one of them by a constant, by an element of order greater than `n`.

This supplies the family `xᵢ` in Bombieri's independence lemma
(`Place.eq_zero_of_sum_pow_mul_eq_zero`): `ℓ(A)` elements of `L(A)` with pairwise distinct orders
at a rational place `P₀`.
-/

@[expose] public section

namespace MaximalLinearCombinations.Weil

variable {E K : Type*} [Field E] [Field K] [Algebra E K]

namespace Place

variable (P : Place E K)

theorem ord_smul {a : E} (ha : a ≠ 0) {x : K} (hx : x ≠ 0) : P.ord (a • x) = P.ord x := by
  have hca : algebraMap E K a ≠ 0 := (map_ne_zero _).mpr ha
  rw [Algebra.smul_def, P.ord_mul hca hx, P.ord_algebraMap ha, zero_add]

/-- Nonzero elements with pairwise distinct orders at `P` are linearly independent over `E`. -/
theorem linearIndependent_of_injective_ord {ι : Type*} (y : ι → K) (hy0 : ∀ i, y i ≠ 0)
    (hinj : Function.Injective fun i => P.ord (y i)) : LinearIndependent E y := by
  classical
  rw [linearIndependent_iff']
  intro s g hg i hi
  by_contra hgi
  set t := s.filter fun j => g j ≠ 0
  have ht : t.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, hgi⟩⟩
  have hts : ∀ {j}, j ∈ t → j ∈ s ∧ g j ≠ 0 := fun hj => Finset.mem_filter.mp hj
  have hz : ∀ j ∈ t, g j • y j ≠ 0 := fun j hj => smul_ne_zero (hts hj).2 (hy0 j)
  have hinj' : Set.InjOn (fun j => P.ord (g j • y j)) t := by
    intro j hj k hk hjk
    simp only [P.ord_smul (hts hj).2 (hy0 j), P.ord_smul (hts hk).2 (hy0 k)] at hjk
    exact hinj hjk
  have hsum : ∑ j ∈ t, g j • y j = 0 := by
    rw [Finset.sum_filter_of_ne fun j _ h => ?_]
    · exact hg
    · intro hg0
      exact h (by rw [hg0, zero_smul])
  exact P.sum_ne_zero_of_injOn_ord ht _ hz hinj' hsum

/-- The orders at `P` of the nonzero elements of a subspace `V`. -/
def ordSet (V : Submodule E K) : Set ℤ :=
  {n | ∃ x ∈ V, x ≠ 0 ∧ P.ord x = n}

variable {P} in
theorem mem_ordSet {V : Submodule E K} {n : ℤ} :
    n ∈ P.ordSet V ↔ ∃ x ∈ V, x ≠ 0 ∧ P.ord x = n := Iff.rfl

/-- A choice of one nonzero element of `V` of each order in `P.ordSet V`. -/
noncomputable def ordRep (V : Submodule E K) (n : P.ordSet V) : K :=
  (mem_ordSet.mp n.2).choose

theorem ordRep_mem (V : Submodule E K) (n : P.ordSet V) : P.ordRep V n ∈ V :=
  (mem_ordSet.mp n.2).choose_spec.1

theorem ordRep_ne_zero (V : Submodule E K) (n : P.ordSet V) : P.ordRep V n ≠ 0 :=
  (mem_ordSet.mp n.2).choose_spec.2.1

theorem ord_ordRep (V : Submodule E K) (n : P.ordSet V) : P.ord (P.ordRep V n) = n :=
  (mem_ordSet.mp n.2).choose_spec.2.2

theorem linearIndependent_ordRep (V : Submodule E K) : LinearIndependent E (P.ordRep V) :=
  P.linearIndependent_of_injective_ord _ (P.ordRep_ne_zero V) fun m n h => by
    simp only [ord_ordRep] at h
    exact Subtype.ext h

/-- A finite-dimensional subspace has only finitely many orders at `P`. -/
theorem finite_ordSet (V : Submodule E K) [FiniteDimensional E V] : (P.ordSet V).Finite := by
  have hli : LinearIndependent E fun n : P.ordSet V => (⟨P.ordRep V n, P.ordRep_mem V n⟩ : V) :=
    LinearIndependent.of_comp V.subtype (P.linearIndependent_ordRep V)
  exact Set.finite_coe_iff.mp hli.finite

/-- At a place of degree one, the representatives of the orders span `V`. -/
theorem span_ordRep (hdeg : P.deg = 1) (V : Submodule E K) [FiniteDimensional E V] :
    Submodule.span E (Set.range (P.ordRep V)) = V := by
  set W := Submodule.span E (Set.range (P.ordRep V))
  have hWV : W ≤ V := Submodule.span_le.mpr (Set.range_subset_iff.mpr (P.ordRep_mem V))
  refine le_antisymm hWV fun x hxV => ?_
  by_contra hxW
  have hne : ∀ w ∈ W, x - w ≠ 0 := fun w hw h => hxW (by rwa [sub_eq_zero.mp h])
  have hord : ∀ w ∈ W, P.ord (x - w) ∈ P.ordSet V := fun w hw =>
    ⟨x - w, V.sub_mem hxV (hWV hw), hne w hw, rfl⟩
  -- choose `w₀ ∈ W` making the order of `x - w₀` as large as possible
  set S := {n | ∃ w ∈ W, P.ord (x - w) = n}
  have hSfin : S.Finite := (P.finite_ordSet V).subset fun n ⟨w, hw, hn⟩ => hn ▸ hord w hw
  obtain ⟨n, ⟨w₀, hw₀, rfl⟩, hmax⟩ :=
    hSfin.exists_maximal ⟨P.ord (x - 0), 0, W.zero_mem, rfl⟩
  set y := x - w₀
  set b := P.ordRep V ⟨P.ord y, hord w₀ hw₀⟩
  have hb0 : b ≠ 0 := P.ordRep_ne_zero V _
  have hbord : P.ord b = P.ord y := P.ord_ordRep V _
  have hy0 : y ≠ 0 := hne w₀ hw₀
  -- `y / b` has order zero, so it is a constant `a` modulo `m_P`
  have hq0 : y * b⁻¹ ≠ 0 := mul_ne_zero hy0 (inv_ne_zero hb0)
  have hqord : P.ord (y * b⁻¹) = 0 := by
    rw [P.ord_mul hy0 (inv_ne_zero hb0), P.ord_inv, hbord, add_neg_cancel]
  obtain ⟨a, ha⟩ := P.exists_v_sub_algebraMap_lt_one hdeg
    ((P.v_le_one_iff hq0).mpr hqord.ge)
  have hbW : b ∈ W := Submodule.subset_span ⟨_, rfl⟩
  have hw₁ : w₀ + a • b ∈ W := W.add_mem hw₀ (W.smul_mem a hbW)
  have hdiff : x - (w₀ + a • b) = b * (y * b⁻¹ - algebraMap E K a) := by
    rw [mul_sub, mul_comm y, ← mul_assoc, mul_inv_cancel₀ hb0, one_mul, Algebra.smul_def]
    ring
  have hr0 : y * b⁻¹ - algebraMap E K a ≠ 0 := fun h =>
    hne _ hw₁ (by rw [hdiff, h, mul_zero])
  have hrpos : 0 < P.ord (y * b⁻¹ - algebraMap E K a) := (P.v_lt_one_iff hr0).mp ha
  have hgt : P.ord y < P.ord (x - (w₀ + a • b)) := by
    rw [hdiff, P.ord_mul hb0 hr0, hbord]
    omega
  exact (hmax ⟨_, hw₁, rfl⟩ hgt.le).not_gt hgt

/-- **Distinct-order bases.** At a place of degree one, a finite-dimensional subspace `V` has
exactly `dim V` distinct orders at `P`. -/
theorem ncard_ordSet (hdeg : P.deg = 1) (V : Submodule E K) [FiniteDimensional E V] :
    (P.ordSet V).ncard = Module.finrank E V := by
  have := (P.finite_ordSet V).fintype
  have h := finrank_span_eq_card (P.linearIndependent_ordRep V)
  rw [P.span_ordRep hdeg V] at h
  rw [h, Set.ncard_eq_toFinset_card', Set.toFinset_card]

/-- At a place of degree one, a finite-dimensional subspace `V` contains `dim V` nonzero elements
with pairwise distinct orders at `P`, in the form used by Bombieri's independence lemma. -/
theorem exists_family_injOn_ord (hdeg : P.deg = 1) (V : Submodule E K) [FiniteDimensional E V] :
    ∃ (s : Finset ℤ) (x : ℤ → K), s.card = Module.finrank E V ∧
      (∀ n ∈ s, x n ∈ V ∧ x n ≠ 0 ∧ P.ord (x n) = n) ∧
      (∀ y ∈ V, y ≠ 0 → P.ord y ∈ s) := by
  classical
  have hfin := P.finite_ordSet V
  refine ⟨hfin.toFinset, fun n => if h : n ∈ P.ordSet V then P.ordRep V ⟨n, h⟩ else 0, ?_, ?_,
    ?_⟩
  · rw [← Set.ncard_eq_toFinset_card _ hfin, P.ncard_ordSet hdeg V]
  · intro n hn
    have h : n ∈ P.ordSet V := hfin.mem_toFinset.mp hn
    simp only [h, ↓reduceDIte]
    exact ⟨P.ordRep_mem V _, P.ordRep_ne_zero V _, P.ord_ordRep V _⟩
  · intro y hy hy0
    exact hfin.mem_toFinset.mpr ⟨y, hy, hy0, rfl⟩

/-- For a function field and a place of degree one, `L(D)` contains `ℓ(D)` nonzero elements with
pairwise distinct orders at `P`, and every nonzero element of `L(D)` has one of these orders. -/
theorem exists_family_injOn_ord_riemannRochSpace (hK : IsFunctionField E K) (hdeg : P.deg = 1)
    (D : Divisor E K) :
    ∃ (s : Finset ℤ) (x : ℤ → K), s.card = ell D ∧
      (∀ n ∈ s, x n ∈ riemannRochSpace D ∧ x n ≠ 0 ∧ P.ord (x n) = n) ∧
      (∀ y ∈ riemannRochSpace D, y ≠ 0 → P.ord y ∈ s) := by
  have := finiteDimensional_riemannRochSpace hK D
  exact P.exists_family_injOn_ord hdeg _

end Place

end MaximalLinearCombinations.Weil
