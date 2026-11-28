module

public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.PowerBasis

/-!
# Certifying irreducibility over a finite field

A polynomial `f` of positive degree over a finite field with `q` elements is irreducible as soon
as it is coprime to `X ^ (q ^ m) - X` for every `m ≥ 1` with `2 m ≤ deg f`: a reducible `f` has
an irreducible factor of degree `m ≤ deg f / 2`, and that factor divides `X ^ (q ^ m) - X`.

For an irreducible monic `f` of degree `n`, the field `AdjoinRoot f` has degree `n` over the base
field and the first `n` powers of its root are linearly independent.
-/

@[expose] public section

open Polynomial

namespace MaximalLinearCombinations

variable {k : Type*} [Field k]

/-- A polynomial over a finite field with `q` elements that is coprime to `X ^ (q ^ m) - X`
whenever `1 ≤ m` and `2 m ≤ deg f` is irreducible. -/
theorem irreducible_of_isCoprime [Finite k] {f : k[X]} (hd : 0 < f.natDegree)
    (h : ∀ m, 0 < m → 2 * m ≤ f.natDegree → IsCoprime f (X ^ Nat.card k ^ m - X)) :
    Irreducible f := by
  have hf0 : f ≠ 0 := ne_zero_of_natDegree_gt hd
  -- a proper factor of degree at most `deg f / 2` would have an irreducible factor dividing some
  -- `X ^ (q ^ m) - X`
  have aux : ∀ c : k[X], c ∣ f → c ≠ 0 → ¬IsUnit c → 2 * c.natDegree ≤ f.natDegree → False := by
    intro c hcf hc0 hcu hdeg
    obtain ⟨g, hg, hgc⟩ := exists_irreducible_of_natDegree_pos
      (natDegree_pos_iff_degree_pos.mpr (degree_pos_of_ne_zero_of_nonunit hc0 hcu))
    have hgpos : 0 < g.natDegree := hg.natDegree_pos
    have hgle : g.natDegree ≤ c.natDegree := natDegree_le_of_dvd hgc hc0
    have hdvd : g ∣ X ^ Nat.card k ^ g.natDegree - X :=
      hg.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp dvd_rfl
    exact hg.not_isUnit ((h _ hgpos (by omega)).isUnit_of_dvd' (hgc.trans hcf) hdvd)
  rw [irreducible_iff]
  refine ⟨fun hu => ?_, fun a b hab => ?_⟩
  · have := natDegree_eq_zero_of_isUnit hu
    omega
  · by_contra hcon
    push Not at hcon
    obtain ⟨ha, hb⟩ := hcon
    have ha0 : a ≠ 0 := left_ne_zero_of_mul (hab ▸ hf0)
    have hb0 : b ≠ 0 := right_ne_zero_of_mul (hab ▸ hf0)
    have hdeg : f.natDegree = a.natDegree + b.natDegree := by rw [hab, natDegree_mul ha0 hb0]
    rcases le_total a.natDegree b.natDegree with hle | hle
    · exact aux a (hab ▸ dvd_mul_right a b) ha0 ha (by omega)
    · exact aux b (hab ▸ dvd_mul_left b a) hb0 hb (by omega)

/-- For an irreducible monic polynomial `f` of degree `n`, the field `AdjoinRoot f` has degree
`n`, the first `n` powers of its root are linearly independent, and the root is a root of `f`. -/
theorem adjoinRoot_data {f : k[X]} [Fact (Irreducible f)] (hmonic : f.Monic) {n : ℕ}
    (hn : f.natDegree = n) :
    Module.finrank k (AdjoinRoot f) = n ∧
      LinearIndependent k (fun i : Fin n => AdjoinRoot.root f ^ (i : ℕ)) ∧
      aeval (AdjoinRoot.root f) f = 0 := by
  have hf0 : f ≠ 0 := hmonic.ne_zero
  refine ⟨?_, ?_, ?_⟩
  · rw [(AdjoinRoot.powerBasis hf0).finrank, AdjoinRoot.powerBasis_dim, hn]
  · have hmin : (minpoly k (AdjoinRoot.root f)).natDegree = n := by
      rw [AdjoinRoot.minpoly_root hf0, hmonic.leadingCoeff, inv_one, map_one, mul_one, hn]
    have h := linearIndependent_pow (K := k) (AdjoinRoot.root f)
    rwa [hmin] at h
  · rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]

end MaximalLinearCombinations
