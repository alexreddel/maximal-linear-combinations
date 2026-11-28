module

public import MaximalLinearCombinations.Forms

/-!
# Counting forms with coefficients in a finite set

For a finite set `S` of elements of a field `E`, the forms of degree `e` in three variables with
all coefficients in `S` lie in a finite set `formsOver e S` with at most `#S ^ ((e + 2).choose 2)`
elements, since a form of degree `e` is determined by its `(e + 2).choose 2` coefficients.
-/

@[expose] public section

open MvPolynomial

namespace MaximalLinearCombinations

/-- The exponent vectors of degree `e` in three variables. -/
abbrev DegExp (e : ℕ) : Type := {m : Fin 3 →₀ ℕ | m.degree = e}

noncomputable instance (e : ℕ) : Fintype (DegExp e) :=
  Fintype.ofEquiv _ (degreeEquivSym (Fin 3) e).symm

theorem card_degExp (e : ℕ) : Fintype.card (DegExp e) = (e + 2).choose 2 := by
  rw [Fintype.card_congr (degreeEquivSym (Fin 3) e), Sym.card_sym_eq_multichoose,
    Fintype.card_fin, Nat.multichoose_eq, show 3 + e - 1 = e + 2 by omega, Nat.choose_symm_add]

variable {E : Type*} [Field E] [DecidableEq E]

/-- A finite set containing every form of degree `e` with coefficients in `S`. -/
noncomputable def formsOver (e : ℕ) (S : Finset E) : Finset (MvPolynomial (Fin 3) E) :=
  (Finset.univ : Finset (DegExp e → S)).image fun c => ∑ m : DegExp e, monomial m.1 (c m : E)

theorem card_formsOver_le (e : ℕ) (S : Finset E) :
    (formsOver e S).card ≤ S.card ^ (e + 2).choose 2 := by
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe, card_degExp]

omit [DecidableEq E] in
/-- The coefficients of a sum of monomials of degree `e`. -/
theorem coeff_sum_monomial_degExp {e : ℕ} (f : DegExp e → E) (m' : Fin 3 →₀ ℕ) :
    (∑ m : DegExp e, monomial m.1 (f m)).coeff m' =
      if hm : m'.degree = e then f ⟨m', hm⟩ else 0 := by
  rw [coeff_sum]
  simp only [coeff_monomial]
  split_ifs with hm
  · rw [Finset.sum_eq_single (⟨m', hm⟩ : DegExp e)]
    · simp
    · intro m _ hne
      have : (m : Fin 3 →₀ ℕ) ≠ m' := fun h => hne (Subtype.ext h)
      simp [this]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · refine Finset.sum_eq_zero fun m _ => ?_
    have : (m : Fin 3 →₀ ℕ) ≠ m' := fun h => hm (h ▸ m.2)
    simp [this]

theorem mem_formsOver {e : ℕ} {S : Finset E} {H : MvPolynomial (Fin 3) E}
    (hH : H.IsHomogeneous e) (hS : ∀ m, H.coeff m ∈ S) : H ∈ formsOver e S := by
  refine Finset.mem_image.mpr ⟨fun m => ⟨H.coeff m.1, hS m.1⟩, Finset.mem_univ _, ?_⟩
  ext m'
  rw [coeff_sum_monomial_degExp]
  split_ifs with hm
  · rfl
  · exact (hH.coeff_eq_zero hm).symm

theorem isHomogeneous_of_mem_formsOver {e : ℕ} {S : Finset E} {H : MvPolynomial (Fin 3) E}
    (h : H ∈ formsOver e S) : H.IsHomogeneous e := by
  obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp h
  exact IsHomogeneous.sum _ _ _ fun m _ => isHomogeneous_monomial _ m.2

/-- There are exactly `Q ^ ((e + 2).choose 2)` forms of degree `e` over a field with `Q`
elements. -/
theorem card_formsOver_univ [Fintype E] (e : ℕ) :
    (formsOver e (Finset.univ : Finset E)).card = Fintype.card E ^ (e + 2).choose 2 := by
  rw [formsOver, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fun,
    Fintype.card_coe, card_degExp, Finset.card_univ]
  intro c c' h
  funext m
  have h1 := congrArg (fun p : MvPolynomial (Fin 3) E => p.coeff m.1) h
  have hm : Finsupp.degree (m : Fin 3 →₀ ℕ) = e := m.2
  simp only [coeff_sum_monomial_degExp, hm, ↓reduceDIte] at h1
  exact Subtype.ext h1

/-- For `x ≥ 1`, the geometric sum satisfies `(x - 1) (1 + x + ⋯ + x ^ (n - 1)) + 1 = x ^ n`. -/
theorem pred_mul_geomSum_add_one {x : ℕ} (hx : 1 ≤ x) (n : ℕ) :
    (x - 1) * ∑ i ∈ Finset.range n, x ^ i + 1 = x ^ n := by
  obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.add_sub_cancel] at *
    rw [pow_succ]
    nlinarith [ih]

end MaximalLinearCombinations
