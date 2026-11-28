module

public import Mathlib.Algebra.MvPolynomial.SchwartzZippel
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Counting the zeros of a form in the affine plane

A nonzero form `H` of degree `e` in three variables over a finite field with `Q` elements has at
most `e Q² / (Q - 1)` zeros of the shape `(a, b, 1)`.  By the Schwartz–Zippel lemma it has at most
`e Q²` zeros in the whole space, and each zero `(a, b, 1)` gives `Q - 1` zeros `(c a, c b, c)`.

This elementary bound is enough for the forms over proper subfields in the counting argument for
degrees at least five.
-/

@[expose] public section

open MvPolynomial Finset

namespace MaximalLinearCombinations

variable {E : Type*} [Field E] [Fintype E] [DecidableEq E]

/-- The zeros `(a, b, 1)` of a polynomial in three variables. -/
noncomputable def affineZeros (H : MvPolynomial (Fin 3) E) : Finset (E × E) :=
  Finset.univ.filter fun p : E × E => eval ![p.1, p.2, 1] H = 0

theorem mem_affineZeros {H : MvPolynomial (Fin 3) E} {p : E × E} :
    p ∈ affineZeros H ↔ eval ![p.1, p.2, 1] H = 0 := by
  simp [affineZeros]

/-- A nonzero form of degree `e` has at most `e Q²` zeros. -/
theorem card_zeros_le {H : MvPolynomial (Fin 3) E} {e : ℕ} (hH : H.IsHomogeneous e)
    (hH0 : H ≠ 0) :
    (Finset.univ.filter fun x : Fin 3 → E => eval x H = 0).card ≤ e * Fintype.card E ^ 2 := by
  have h := schwartz_zippel_totalDegree hH0 (Finset.univ : Finset E)
  rw [Fintype.piFinset_univ, hH.totalDegree hH0, Finset.card_univ] at h
  have hQ : (0 : ℚ≥0) < Fintype.card E := by exact_mod_cast Fintype.card_pos
  rw [div_le_div_iff₀ (pow_pos hQ 3) hQ] at h
  have h' : (Finset.univ.filter fun x : Fin 3 → E => eval x H = 0).card * Fintype.card E ≤
      e * Fintype.card E ^ 2 * Fintype.card E := by
    have : (e : ℚ≥0) * (Fintype.card E : ℚ≥0) ^ 3 =
        ((e * Fintype.card E ^ 2 * Fintype.card E : ℕ) : ℚ≥0) := by
      push_cast
      ring
    rw [this] at h
    exact_mod_cast h
  exact Nat.le_of_mul_le_mul_right h' Fintype.card_pos

/-- A nonzero form of degree `e` has at most `e Q² / (Q - 1)` zeros of the shape `(a, b, 1)`. -/
theorem card_affineZeros_mul_le {H : MvPolynomial (Fin 3) E} {e : ℕ} (hH : H.IsHomogeneous e)
    (hH0 : H ≠ 0) : (affineZeros H).card * (Fintype.card E - 1) ≤ e * Fintype.card E ^ 2 := by
  refine le_trans ?_ (card_zeros_le hH hH0)
  rw [← Fintype.card_units, ← Finset.card_univ (α := Eˣ), ← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun pc => ![(pc.2 : E) * pc.1.1, (pc.2 : E) * pc.1.2, pc.2])
    (fun pc hpc => ?_) (fun pc _ pc' _ h => ?_)
  · have hp := mem_affineZeros.mp (Finset.mem_product.mp hpc).1
    have hsmul : (![(pc.2 : E) * pc.1.1, (pc.2 : E) * pc.1.2, pc.2] : Fin 3 → E) =
        (pc.2 : E) • ![pc.1.1, pc.1.2, 1] := by
      funext i
      fin_cases i <;> simp
    rw [Finset.mem_coe, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    change eval ![(pc.2 : E) * pc.1.1, (pc.2 : E) * pc.1.2, pc.2] H = 0
    rw [hsmul, hH.eval_smul, hp, mul_zero]
  · have h2 := congrFun h 2
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at h0 h1 h2
    have hu : pc.2 = pc'.2 := Units.ext h2
    rw [← hu] at h0 h1
    exact Prod.ext (Prod.ext (mul_left_cancel₀ pc.2.ne_zero h0)
      (mul_left_cancel₀ pc.2.ne_zero h1)) hu

end MaximalLinearCombinations
