module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# The Frobenius automorphism of an algebraic extension of a finite field

For a finite field `k` and an algebraic extension `K` of `k`, the map `x ↦ x ^ #k` is an
automorphism `frob k K` of `K` over `k`.  The elements of `K` it fixes are exactly the elements
of `k`, and its `n`-th power fixes every element of a subextension of degree `n`.
-/

@[expose] public section

open Polynomial

namespace MaximalLinearCombinations

variable (k : Type*) [Field k] [Finite k] (K : Type*) [Field K] [Algebra k K]
  [Algebra.IsAlgebraic k K]

/-- The Frobenius automorphism `x ↦ x ^ #k` of an algebraic extension `K` of a finite field
`k`. -/
noncomputable def frob : K ≃ₐ[k] K :=
  letI := Fintype.ofFinite k
  FiniteField.frobeniusAlgEquivOfAlgebraic k K

variable {K}

theorem frob_apply (x : K) : frob k K x = x ^ Nat.card k := by
  let := Fintype.ofFinite k
  rw [Nat.card_eq_fintype_card]
  rfl

theorem frob_pow_apply (n : ℕ) (x : K) : (frob k K ^ n) x = x ^ Nat.card k ^ n := by
  induction n generalizing x with
  | zero => simp
  | succ n ih => rw [pow_succ, AlgEquiv.mul_apply, frob_apply, ih, ← pow_mul, ← pow_succ']

/-- If the image of an injective map from a set with `q > 1` elements consists of roots of
`X ^ q - X`, then it contains every root, since there are at most `q` of them. -/
private theorem mem_range_of_pow_card_eq_self {E : Type*} [Fintype E] {f : E → K}
    (hf : Function.Injective f) (hq : 1 < Fintype.card E)
    (hfq : ∀ a, f a ^ Fintype.card E = f a) {x : K} (hx : x ^ Fintype.card E = x) :
    x ∈ Set.range f := by
  classical
  set g : K[X] := X ^ Fintype.card E - X with hg
  have hg0 : g ≠ 0 := X_pow_sub_X_ne_zero hq
  have hroot : ∀ y : K, y ^ Fintype.card E = y → y ∈ g.roots := fun y hy => by
    rw [mem_roots hg0, hg, IsRoot.def, eval_sub, eval_pow, eval_X, hy, sub_self]
  by_contra hmem
  have hZ : (insert x (Finset.univ.image f)).val ⊆ g.roots := by
    intro y hy
    rw [Finset.mem_val, Finset.mem_insert, Finset.mem_image] at hy
    rcases hy with rfl | ⟨a, -, rfl⟩
    · exact hroot _ hx
    · exact hroot _ (hfq a)
  have hcard := card_le_degree_of_subset_roots hZ
  rw [Finset.card_insert_of_notMem (by simpa using hmem), Finset.card_image_of_injective _ hf,
    Finset.card_univ, natDegree_X_pow_sub_X hq] at hcard
  omega

/-- The elements fixed by Frobenius are exactly the elements of the base field. -/
theorem frob_apply_eq_self_iff {x : K} :
    frob k K x = x ↔ x ∈ Set.range (algebraMap k K) := by
  let := Fintype.ofFinite k
  constructor
  · intro hx
    rw [frob_apply, Nat.card_eq_fintype_card] at hx
    exact mem_range_of_pow_card_eq_self (algebraMap k K).injective Fintype.one_lt_card
      (fun a => by rw [← map_pow, FiniteField.pow_card]) hx
  · rintro ⟨a, rfl⟩
    exact (frob k K).commutes a

/-- The `n`-th power of Frobenius fixes every element of a subextension of degree `n`. -/
theorem frob_pow_finrank_apply {E : Type*} [Field E] [Algebra k E] [FiniteDimensional k E]
    (f : E →ₐ[k] K) (x : E) : (frob k K ^ Module.finrank k E) (f x) = f x := by
  have : Finite E := Module.finite_of_finite k
  let := Fintype.ofFinite E
  rw [frob_pow_apply, ← map_pow, ← Module.natCard_eq_pow_finrank (K := k) (V := E),
    Nat.card_eq_fintype_card, FiniteField.pow_card]

/-- An element fixed by the `n`-th power of Frobenius lies in every subextension of degree
`n`. -/
theorem mem_range_of_frob_pow_finrank_apply_eq {E : Type*} [Field E] [Algebra k E]
    [FiniteDimensional k E] (f : E →ₐ[k] K) {x : K}
    (hx : (frob k K ^ Module.finrank k E) x = x) : x ∈ Set.range f := by
  have : Finite E := Module.finite_of_finite k
  let := Fintype.ofFinite E
  rw [frob_pow_apply, ← Module.natCard_eq_pow_finrank (K := k) (V := E),
    Nat.card_eq_fintype_card] at hx
  exact mem_range_of_pow_card_eq_self f.injective Fintype.one_lt_card
    (fun a => by rw [← map_pow, FiniteField.pow_card]) hx

end MaximalLinearCombinations
