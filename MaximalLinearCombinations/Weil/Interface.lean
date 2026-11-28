module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.RingTheory.Valuation.Basic

/-!
# The Weil bound for function fields: the statement

This file states `WeilBound`, which connects the two halves of the proof of `PointBound`:

* the Weil bound for function fields of one variable over a finite field (equivalently, for
  smooth projective curves), proved in `Weil/Smooth/`;
* the passage from it to plane curves that may be singular, which derives `PointBound`, in
  `Weil/Singular/`.

## The objects

Let `E` be a field and `K` a field containing `E`.

* `IsFunctionField E K`: `K` is a function field of one variable over `E` (it is a finite
  extension of `E(x)` for some `x` transcendental over `E`) whose field of constants is `E`
  (every element of `K` algebraic over `E` lies in `E`).
* `Place E K`: a place of `K/E`, given by its normalised discrete valuation: a valuation
  `v : K → ℤᵐ⁰` that is trivial on `E` and surjective.  An element `x` with `ord_P x = n` has
  `v x = exp (-n)`; so `v x ≤ 1` means that `x` is regular at `P`.
* `Place.deg P`: the degree of `P`, the dimension over `E` of its residue field
  `O_P / m_P`, where `O_P = {v ≤ 1}` and `m_P = {v < 1}`.
* `Divisor E K`: finitely supported functions from places to `ℤ`; `divisorDeg D` is
  `∑ D(P) deg P`.
* `riemannRochSpace D`: `L(D) = {x : ord_P x ≥ -D(P) for every P}`, that is,
  `v_P x ≤ exp (D P)` for every `P`; `ell D` is its dimension over `E`.
* `degreeOnePlaces E K`: the places of degree one (the rational points of the smooth model).

## The statement

`WeilBound`: if `E` is finite with `q` elements, `K/E` is a function field, and `γ` is a
natural number such that Riemann's inequality `ℓ(D) ≥ deg D + 1 - γ` holds for every divisor
`D`, then `K` has finitely many places of degree one, and their number `N` satisfies
`N ≤ q + 1 + 2 γ √q`.

Since the genus `g` is the least `γ` for which Riemann's inequality holds, this is the Weil
bound `N ≤ q + 1 + 2 g √q`, stated without naming the genus.
-/

@[expose] public section

open IntermediateField

namespace MaximalLinearCombinations.Weil

variable (E K : Type*) [Field E] [Field K] [Algebra E K]

/-- `K` is a function field of one variable over `E` whose field of constants is `E`. -/
structure IsFunctionField : Prop where
  exists_transcendental : ∃ x : K, Transcendental E x ∧ FiniteDimensional E⟮x⟯ K
  algebraic_mem_range : ∀ y : K, IsAlgebraic E y → y ∈ Set.range (algebraMap E K)

/-- A place of `K/E`, given by its normalised discrete valuation: a surjective valuation with
values in `ℤᵐ⁰`, trivial on `E`. -/
@[ext]
structure Place where
  /-- The normalised valuation of the place. -/
  v : Valuation K (WithZero (Multiplicative ℤ))
  surjective : Function.Surjective v
  trivial_on : ∀ a : E, a ≠ 0 → v (algebraMap E K a) = 1

namespace Place

variable {E K}

/-- The elements `x` with `v x ≤ c`, an `E`-subspace of `K`. -/
def ball (P : Place E K) (c : WithZero (Multiplicative ℤ)) : Submodule E K where
  carrier := {x | P.v x ≤ c}
  add_mem' {x y} hx hy := (P.v.map_add x y).trans (max_le hx hy)
  zero_mem' := by simp
  smul_mem' a x hx := by
    by_cases ha : a = 0
    · simp [ha]
    · simpa only [Set.mem_ofPred_eq, Algebra.smul_def, map_mul, P.trivial_on a ha, one_mul]
        using hx

/-- The elements `x` with `v x < 1` (the maximal ideal of the place), an `E`-subspace of `K`. -/
def maximalIdeal (P : Place E K) : Submodule E K where
  carrier := {x | P.v x < 1}
  add_mem' {x y} hx hy := lt_of_le_of_lt (P.v.map_add x y) (max_lt hx hy)
  zero_mem' := by simp
  smul_mem' a x hx := by
    by_cases ha : a = 0
    · simp [ha]
    · simpa only [Set.mem_ofPred_eq, Algebra.smul_def, map_mul, P.trivial_on a ha, one_mul]
        using hx

/-- The valuation ring `O_P = {x | v x ≤ 1}` of the place, as an `E`-subspace of `K`. -/
def valuationRing (P : Place E K) : Submodule E K := P.ball 1

/-- The degree of a place: the dimension over `E` of its residue field `O_P / m_P`. -/
noncomputable def deg (P : Place E K) : ℕ :=
  Module.finrank E (P.valuationRing ⧸ P.maximalIdeal.comap P.valuationRing.subtype)

end Place

/-- Divisors of `K/E`: finitely supported integer combinations of places. -/
abbrev Divisor := Place E K →₀ ℤ

variable {E K}

/-- The degree `∑ D(P) deg P` of a divisor. -/
noncomputable def divisorDeg (D : Divisor E K) : ℤ :=
  D.sum fun P n => n * (P.deg : ℤ)

/-- The Riemann–Roch space `L(D) = {x | ord_P x ≥ -D(P) for every place P}`. -/
def riemannRochSpace (D : Divisor E K) : Submodule E K :=
  ⨅ P : Place E K, P.ball (WithZero.exp (D P))

/-- `ℓ(D)`, the dimension of the Riemann–Roch space. -/
noncomputable def ell (D : Divisor E K) : ℕ :=
  Module.finrank E (riemannRochSpace D)

variable (E K)

/-- The places of degree one. -/
def degreeOnePlaces : Set (Place E K) :=
  {P | P.deg = 1}

/-- **The Weil bound** for function fields of one variable over a finite field, in a form that
does not name the genus: whenever Riemann's inequality `ℓ(D) ≥ deg D + 1 - γ` holds for every
divisor, the number `N` of places of degree one is finite and `N ≤ q + 1 + 2 γ √q`. -/
def WeilBound : Prop :=
  ∀ (E K : Type) [Field E] [Fintype E] [Field K] [Algebra E K], IsFunctionField E K →
    ∀ γ : ℕ, (∀ D : Divisor E K, divisorDeg D + 1 - (γ : ℤ) ≤ (ell D : ℤ)) →
      (degreeOnePlaces E K).Finite ∧
        ((degreeOnePlaces E K).ncard : ℝ) ≤
          Fintype.card E + 1 + 2 * γ * Real.sqrt (Fintype.card E)

end MaximalLinearCombinations.Weil
