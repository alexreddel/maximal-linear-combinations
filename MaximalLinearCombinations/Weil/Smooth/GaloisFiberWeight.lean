module

public import Mathlib.RingTheory.RamificationInertia.Basic

/-!
# Residue degrees in an unramified fiber

In a finite flat extension of algebras over a field, the sum of residue degrees in a
fiber with ramification indices one is the residue degree downstairs times the rank
of the extension. For a Galois extension the rank is the order of the Galois group.
-/

@[expose] public section

namespace MaximalLinearCombinations.Weil

variable {E A B : Type*} [Field E] [CommRing A] [CommRing B]
  [Algebra E A] [Algebra E B] [Algebra A B] [IsScalarTower E A B]

/-- Over the constant field, the degree of a residue field above a maximal ideal is
the degree of the residue field below it times the inertia degree. -/
theorem finrank_quotient_eq_mul_inertiaDeg [Algebra.IsIntegral A B]
    (p : Ideal A) [p.IsMaximal] (q : p.primesOver B) :
    Module.finrank E (B ⧸ q.1) = Module.finrank E (A ⧸ p) * q.1.inertiaDeg A := by
  let := Ideal.Quotient.field p
  let := Ideal.Quotient.field q.1
  rw [Ideal.inertiaDeg_eq_of_isMaximal p q.1, Module.finrank_mul_finrank]

variable [IsDomain A] [Module.Finite A B] [Module.Flat A B]
  (p : Ideal A) [p.IsMaximal] [Fintype (p.primesOver B)]

/-- The sum of residue degrees of the primes in a fiber with ramification indices one. -/
theorem sum_finrank_quotient_eq_mul_finrank_of_unramified
    (he : ∀ q : p.primesOver B, q.1.ramificationIdx A = 1) :
    ∑ q : p.primesOver B, Module.finrank E (B ⧸ q.1) =
      Module.finrank E (A ⧸ p) * Module.finrank A B := by
  rw [← Ideal.sum_ramification_inertia_eq_finrank p B, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [finrank_quotient_eq_mul_inertiaDeg p q, he q, one_mul]

/-- In the Galois case, the sum of residue degrees of an unramified fiber is the
residue degree of its base prime times the order of the Galois group. -/
theorem sum_finrank_quotient_eq_mul_card_of_unramified [IsDomain B]
    {G : Type*} [Group G] [MulSemiringAction G B] [IsGaloisGroup G A B]
    (he : ∀ q : p.primesOver B, q.1.ramificationIdx A = 1) :
    ∑ q : p.primesOver B, Module.finrank E (B ⧸ q.1) =
      Module.finrank E (A ⧸ p) * Nat.card G := by
  have : Finite G := IsGaloisGroup.finite G A B
  rw [sum_finrank_quotient_eq_mul_finrank_of_unramified p he,
    IsGaloisGroup.card_eq_finrank' G A B]

end MaximalLinearCombinations.Weil
