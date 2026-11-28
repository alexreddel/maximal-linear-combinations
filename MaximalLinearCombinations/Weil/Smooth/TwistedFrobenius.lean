module

public import Mathlib.RingTheory.Frobenius
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.RingTheory.Finiteness.Cardinality

/-!
# Frobenius substitutions at unramified primes

A power of the constant-field Frobenius lifts to a substitution at a prime in an
invariant extension precisely when it fixes the residue field of the base prime.
Unramifiedness makes that substitution unique for a faithful action.
-/

@[expose] public section

namespace MaximalLinearCombinations.Weil

variable {R S G : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [Group G] [MulSemiringAction G S] [SMulCommClass G R S]

/-- The substitution `σ` induces the `(#E)^n` power map at the prime `Q`. -/
def IsFrobeniusPowerAt (E : Type*) (Q : Ideal S) (σ : G) (n : ℕ) : Prop :=
  ∀ x : S, Ideal.Quotient.mk Q (σ • x) = (Ideal.Quotient.mk Q x) ^ (Nat.card E ^ n)

namespace IsFrobeniusPowerAt

open scoped Pointwise

variable {E : Type*} [Field E] [Finite E] {Q : Ideal S} {σ τ : G} {n : ℕ}

variable [Finite G] [Algebra.IsInvariant R S G] [Q.IsPrime] [Finite (S ⧸ Q)]

private theorem arithFrobAt_pow_mk (m : ℕ) (x : S) :
    Ideal.Quotient.mk Q ((arithFrobAt R G Q ^ m) • x) =
      Ideal.Quotient.mk Q x ^ (Nat.card (R ⧸ Q.under R) ^ m) := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    have hF : Ideal.Quotient.mk Q (arithFrobAt R G Q • x) =
        Ideal.Quotient.mk Q x ^ Nat.card (R ⧸ Q.under R) :=
      (IsArithFrobAt.arithFrobAt R G Q).mk_apply x
    rw [pow_succ, mul_smul, ih, hF, ← pow_mul, pow_succ']

/-- A Frobenius substitution exists exactly when the degree of the base residue field
divides the exponent index. -/
theorem exists_iff_dvd [Algebra E R] :
    (∃ σ : G, IsFrobeniusPowerAt E Q σ n) ↔ Module.finrank E (R ⧸ Q.under R) ∣ n := by
  let P := Q.under R
  have hi : Function.Injective (algebraMap (R ⧸ P) (S ⧸ Q)) :=
    Ideal.algebraMap_quotient_injective (I := Q)
  have hfinite : Finite (R ⧸ P) := Finite.of_injective _ hi
  have hmax : P.IsMaximal := Ideal.Quotient.maximal_of_isField _
    (Finite.isField_of_domain (R ⧸ P))
  let := Ideal.Quotient.field P
  let := Fintype.ofFinite E
  have : Module.Finite E (R ⧸ P) := Module.Finite.of_finite
  constructor
  · rintro ⟨σ, hσ⟩
    have hpow (a : R ⧸ P) : a ^ (Nat.card E ^ n) = a := by
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
      apply hi
      rw [map_pow]
      change Ideal.Quotient.mk Q (algebraMap R S r) ^ _ =
        Ideal.Quotient.mk Q (algebraMap R S r)
      have hcomm : σ • algebraMap R S r = algebraMap R S r :=
        (MulSemiringAction.toAlgHom R S σ).commutes r
      simpa only [hcomm] using (hσ (algebraMap R S r)).symm
    have h1 : FiniteField.frobeniusAlgEquivOfAlgebraic E (R ⧸ P) ^ n = 1 := by
      ext a
      rw [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate,
        ← Nat.card_eq_fintype_card]
      exact hpow a
    rw [← FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic, orderOf_dvd_iff_pow_eq_one]
    exact h1
  · rintro ⟨m, hm⟩
    refine ⟨arithFrobAt R G Q ^ m, fun x => ?_⟩
    rw [arithFrobAt_pow_mk, Module.natCard_eq_pow_finrank (K := E), ← pow_mul, ← hm]

omit [Field E] [Finite E] in
/-- At an unramified prime, distinct automorphisms in a faithful action cannot induce
the same Frobenius power. -/
theorem eq_of_isUnramifiedAt [FaithfulSMul G S] [IsDomain S] [IsNoetherianRing S]
    [Algebra.IsUnramifiedAt R Q] (hσ : IsFrobeniusPowerAt E Q σ n)
    (hτ : IsFrobeniusPowerAt E Q τ n) : σ = τ := by
  let F : G := arithFrobAt R G Q
  have hF : IsArithFrobAt R F Q := IsArithFrobAt.arithFrobAt R G Q
  have hsame (x : S) : Ideal.Quotient.mk Q (σ • x) = Ideal.Quotient.mk Q (τ • x) :=
    (hσ x).trans (hτ x).symm
  have hcomp : IsArithFrobAt R (σ * τ⁻¹ * F) Q := by
    intro x
    rw [← Ideal.Quotient.eq]
    change Ideal.Quotient.mk Q ((σ * τ⁻¹ * F) • x) =
      Ideal.Quotient.mk Q (x ^ Nat.card (R ⧸ Q.under R))
    rw [mul_smul, mul_smul, hsame, ← mul_smul, mul_inv_cancel, one_smul, map_pow]
    exact hF.mk_apply x
  have heq := hcomp.eq_of_isUnramifiedAt hF (by
    intro x hx
    exact mem_nonZeroDivisors_iff_ne_zero.mpr fun hx0 => hx (hx0 ▸ Q.zero_mem))
  have hgroup : σ * τ⁻¹ * F = F :=
    FaithfulSMul.eq_of_smul_eq_smul fun x => DFunLike.congr_fun heq x
  have hone : σ * τ⁻¹ = 1 := mul_right_cancel (hgroup.trans (one_mul F).symm)
  exact mul_inv_eq_one.mp hone

/-- The divisibility condition determines a unique substitution at an unramified prime. -/
theorem existsUnique_iff_dvd [Algebra E R] [FaithfulSMul G S] [IsDomain S] [IsNoetherianRing S]
    [Algebra.IsUnramifiedAt R Q] :
    (∃! σ : G, IsFrobeniusPowerAt E Q σ n) ↔ Module.finrank E (R ⧸ Q.under R) ∣ n := by
  have hex := exists_iff_dvd (R := R) (G := G) (Q := Q) (n := n) (E := E)
  constructor
  · rintro ⟨σ, hσ, _⟩
    exact hex.mp ⟨σ, hσ⟩
  · intro hd
    obtain ⟨σ, hσ⟩ := hex.mpr hd
    exact ⟨σ, hσ, fun _ hτ => hτ.eq_of_isUnramifiedAt (R := R) hσ⟩

end IsFrobeniusPowerAt

end MaximalLinearCombinations.Weil
