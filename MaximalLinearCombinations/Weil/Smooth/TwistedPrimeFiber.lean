module

public import MaximalLinearCombinations.Weil.Smooth.TwistedFrobenius

/-!
# Counting Frobenius substitutions in one fiber

Every prime in an unramified fiber with eligible residue degree contributes to
exactly one of the twisted counts. Summing over substitutions therefore recovers
the total weight of that fiber.
-/

@[expose] public section

namespace MaximalLinearCombinations.Weil

variable {E R S G : Type*} [Field E] [Finite E] [CommRing R] [CommRing S]
  [Algebra E R] [Algebra R S] [IsDomain S] [IsNoetherianRing S]
  [Group G] [Fintype G] [MulSemiringAction G S] [FaithfulSMul G S]
  [SMulCommClass G R S] [Algebra.IsInvariant R S G]

open Classical in
/-- Summing the weights of the twisted primes over all substitutions counts every prime
of an unramified fiber exactly once when its base degree divides the exponent index. -/
theorem sum_twisted_prime_fiber (p : Ideal R) [Fintype (p.primesOver S)] {n : ℕ}
    (hres : ∀ q : p.primesOver S, Finite (S ⧸ q.1))
    (hunram : ∀ q : p.primesOver S, Algebra.IsUnramifiedAt R q.1)
    (hd : Module.finrank E (R ⧸ p) ∣ n) (w : p.primesOver S → ℕ) :
    (∑ σ : G, ∑ q : p.primesOver S, if IsFrobeniusPowerAt E q.1 σ n then w q else 0) =
      ∑ q : p.primesOver S, w q := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  have : q.1.IsPrime := q.2.1
  have : Finite (S ⧸ q.1) := hres q
  have : Algebra.IsUnramifiedAt R q.1 := hunram q
  have hdeg : Module.finrank E (R ⧸ q.1.under R) ∣ n := by
    rw [← q.2.2.over]
    exact hd
  obtain ⟨σ, hσ, huniq⟩ :=
    (IsFrobeniusPowerAt.existsUnique_iff_dvd (E := E) (G := G)).mpr hdeg
  rw [Finset.sum_eq_single σ, ite_eq_left hσ]
  · intro τ _ hτ
    exact ite_eq_right fun h => hτ (huniq τ h)
  · intro h
    exact absurd (Finset.mem_univ σ) h

end MaximalLinearCombinations.Weil
