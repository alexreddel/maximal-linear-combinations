module

public import MaximalLinearCombinations.Weil.Singular.Places
public import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# From affine points to places

An affine point of a plane curve gives an evaluation map of its coordinate ring into the
base field. If the local ring at that point is a DVR, this determines a degree-one place.
Distinct such points give distinct places.
-/

@[expose] public section

open MvPolynomial

namespace MaximalLinearCombinations.Weil

variable {E : Type*} [Field E]

/-- The coordinate ring of the affine plane equation `f = 0`. -/
abbrev AffineCoordinateRing (f : MvPolynomial (Fin 2) E) :=
  MvPolynomial (Fin 2) E ⧸ Ideal.span ({f} : Set (MvPolynomial (Fin 2) E))

theorem AffineCoordinateRing.isDomain_of_irreducible {f : MvPolynomial (Fin 2) E}
    (hf : Irreducible f) : IsDomain (AffineCoordinateRing f) := by
  have : (Ideal.span ({f} : Set (MvPolynomial (Fin 2) E))).IsPrime :=
    Ideal.isPrime_span_singleton_of_prime hf.prime
  infer_instance

/-- An affine point with coordinates in the base field and satisfying the equation `f = 0`. -/
abbrev AffinePoint (f : MvPolynomial (Fin 2) E) :=
  {p : E × E // MvPolynomial.eval ![p.1, p.2] f = 0}

namespace AffinePoint

variable {f : MvPolynomial (Fin 2) E}

/-- Evaluation of a function in the affine coordinate ring at an affine point. -/
noncomputable def eval (p : AffinePoint f) : AffineCoordinateRing f →ₐ[E] E :=
  Ideal.Quotient.liftₐ _ (aeval ![p.val.1, p.val.2]) <| by
    intro g hg
    obtain ⟨h, rfl⟩ := Ideal.mem_span_singleton.mp hg
    rw [map_mul, show aeval ![p.val.1, p.val.2] f = 0 from p.property, zero_mul]

@[simp]
theorem eval_mk (p : AffinePoint f) (g : MvPolynomial (Fin 2) E) :
    p.eval (Ideal.Quotient.mk _ g) = MvPolynomial.eval ![p.val.1, p.val.2] g :=
  Ideal.Quotient.lift_mk _ _ _

/-- The maximal ideal of functions vanishing at an affine point. -/
noncomputable def maximalIdeal (p : AffinePoint f) : Ideal (AffineCoordinateRing f) :=
  RingHom.ker p.eval.toRingHom

instance (p : AffinePoint f) : p.maximalIdeal.IsPrime := RingHom.ker_isPrime p.eval

instance (p : AffinePoint f) : p.maximalIdeal.IsMaximal :=
  RingHom.ker_isMaximal_of_surjective p.eval fun a => ⟨algebraMap E _ a, p.eval.commutes a⟩

@[simp]
theorem mem_maximalIdeal (p : AffinePoint f) (x : AffineCoordinateRing f) :
    x ∈ p.maximalIdeal ↔ p.eval x = 0 := Iff.rfl

theorem eq_of_maximalIdeal_eq {p q : AffinePoint f} (h : p.maximalIdeal = q.maximalIdeal) :
    p = q := by
  have he (x : AffineCoordinateRing f) : p.eval x = q.eval x := by
    have hp : x - algebraMap E _ (p.eval x) ∈ p.maximalIdeal := by simp
    rw [h, mem_maximalIdeal, map_sub, q.eval.commutes, Algebra.algebraMap_self_apply] at hp
    exact (sub_eq_zero.mp hp).symm
  apply Subtype.ext
  refine Prod.ext ?_ ?_
  · simpa using he (Ideal.Quotient.mk _ (X 0))
  · simpa using he (Ideal.Quotient.mk _ (X 1))

/-- The degree-one place at a point whose local ring is a DVR. -/
noncomputable def place [IsDomain (AffineCoordinateRing f)] (p : AffinePoint f)
    [IsDiscreteValuationRing (Localization.AtPrime p.maximalIdeal)] :
    Place E (FractionRing (AffineCoordinateRing f)) :=
  Place.ofPrimeLocalization E p.maximalIdeal

theorem place_deg [IsDomain (AffineCoordinateRing f)] (p : AffinePoint f)
    [IsDiscreteValuationRing (Localization.AtPrime p.maximalIdeal)] : p.place.deg = 1 :=
  Place.ofPrimeLocalization_deg_eq_one E p.maximalIdeal p.eval rfl

/-- Affine points whose local rings are DVRs inject into the degree-one places. -/
noncomputable def degreeOnePlacesEmbedding [IsDomain (AffineCoordinateRing f)] :
    {p : AffinePoint f // IsDiscreteValuationRing (Localization.AtPrime p.maximalIdeal)} ↪
      degreeOnePlaces E (FractionRing (AffineCoordinateRing f)) where
  toFun p :=
    letI := p.property
    ⟨p.val.place, p.val.place_deg⟩
  inj' := by
    intro p q hpq
    have := p.property
    have := q.property
    apply Subtype.ext
    apply eq_of_maximalIdeal_eq
    exact Place.eq_of_ofPrimeLocalization_eq E _ (congrArg Subtype.val hpq)

end AffinePoint

end MaximalLinearCombinations.Weil
