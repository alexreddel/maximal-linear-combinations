module

public import MaximalLinearCombinations.Forms
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.RingTheory.PowerBasis

/-!
# Detecting that no form of a given degree vanishes at a point

To show that no nonzero form of degree `e` is killed by a linear map `φ` (for instance,
evaluation at a point), it is enough to check that `φ` sends the monomials of degree `e` to a
linearly independent family: the monomials are then themselves independent, so by counting they
span the forms of degree `e`, and `φ` is injective on them.

This file also contains the fact that in an extension of prime degree, the powers of any element
outside the base field are linearly independent.
-/

@[expose] public section

open MvPolynomial

namespace MaximalLinearCombinations

variable {k : Type*} [Field k]

/-- A linear map that sends a family of the right size to a linearly independent family is
injective. -/
theorem injective_of_linearIndependent_comp {V U ι : Type*} [AddCommGroup V] [Module k V]
    [Module.Finite k V] [AddCommGroup U] [Module k U] [Fintype ι] (ψ : V →ₗ[k] U) (b : ι → V)
    (hcard : Fintype.card ι = Module.finrank k V) (hli : LinearIndependent k (ψ ∘ b)) :
    Function.Injective ψ := by
  have hb : LinearIndependent k b := LinearIndependent.of_comp ψ hli
  have hspan : Submodule.span k (Set.range b) = ⊤ := hb.span_eq_top_of_card_eq_finrank' hcard
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  have hxs : x ∈ Submodule.span k (Set.range b) := hspan ▸ Submodule.mem_top
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp hxs
  have h0 : ∑ i, c i • (ψ ∘ b) i = 0 := by simpa [map_sum] using hx
  have hc := Fintype.linearIndependent_iff.mp hli c h0
  simp [hc]

/-- If a linear map sends the monomials `x ^ A m * y ^ B m * z ^ C m` of degree `e` to a linearly
independent family, and there are as many of them as the dimension of the space of forms of
degree `e`, then the map kills no nonzero form of degree `e`. -/
theorem eq_zero_of_linearIndependent_monomials {e n : ℕ} (expA expB expC : Fin n → ℕ)
    (hdeg : ∀ m, expA m + expB m + expC m = e) (hn : n = (e + 2).choose 2) {U : Type*}
    [AddCommGroup U] [Module k U] (φ : MvPolynomial (Fin 3) k →ₗ[k] U)
    (hli : LinearIndependent k fun m => φ (X 0 ^ expA m * X 1 ^ expB m * X 2 ^ expC m))
    {G : MvPolynomial (Fin 3) k} (hG : G.IsHomogeneous e) (h : φ G = 0) : G = 0 := by
  have hmono : ∀ m, (X 0 ^ expA m * X 1 ^ expB m * X 2 ^ expC m :
      MvPolynomial (Fin 3) k).IsHomogeneous e := fun m => by
    have h' := (((isHomogeneous_X k (0 : Fin 3)).pow (expA m)).mul
      ((isHomogeneous_X k (1 : Fin 3)).pow (expB m))).mul
      ((isHomogeneous_X k (2 : Fin 3)).pow (expC m))
    rwa [one_mul, one_mul, one_mul, hdeg m] at h'
  let b : Fin n → homogeneousSubmodule (Fin 3) k e := fun m => ⟨_, hmono m⟩
  have hinj := injective_of_linearIndependent_comp
    (φ.domRestrict (homogeneousSubmodule (Fin 3) k e)) b
    (by rw [Fintype.card_fin, finrank_homogeneousSubmodule_fin_three, hn]) hli
  have h0 : (⟨G, hG⟩ : homogeneousSubmodule (Fin 3) k e) = 0 := hinj (by simpa using h)
  exact congrArg Subtype.val h0

/-- The value of a monomial at a point. -/
theorem aeval_monomial_three {E : Type*} [CommRing E] [Algebra k E] (a b c : E) (i j l : ℕ) :
    aeval ![a, b, c] (X 0 ^ i * X 1 ^ j * X 2 ^ l : MvPolynomial (Fin 3) k) =
      a ^ i * b ^ j * c ^ l := by
  simp

/-- In an extension of prime degree `p`, the first `p` powers of an element outside the base
field are linearly independent. -/
theorem linearIndependent_pow_of_finrank_prime {E : Type*} [Field E] [Algebra k E]
    [FiniteDimensional k E] {p : ℕ} (hp : p.Prime) (hE : Module.finrank k E = p) {β : E}
    (hβ : β ∉ (algebraMap k E).range) : LinearIndependent k fun i : Fin p => β ^ (i : ℕ) := by
  have hint : IsIntegral k β := Algebra.IsIntegral.isIntegral β
  have hdvd : (minpoly k β).natDegree ∣ p := by
    rw [← IntermediateField.adjoin.finrank hint, ← hE]
    exact Dvd.intro _ (Module.finrank_mul_finrank k (IntermediateField.adjoin k {β}) E)
  have hdeg : (minpoly k β).natDegree = p := by
    rcases (Nat.dvd_prime hp).mp hdvd with h1 | h1
    · exact absurd (minpoly.natDegree_eq_one_iff.mp h1) hβ
    · exact h1
  have h := linearIndependent_pow (K := k) β
  rwa [hdeg] at h

end MaximalLinearCombinations
