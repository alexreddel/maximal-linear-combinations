module

public import MaximalLinearCombinations.Weil.Singular.AffineNormalization
public import MaximalLinearCombinations.Weil.Singular.HilbertFunction
public import MaximalLinearCombinations.Weil.Singular.PlanePoles
public import MaximalLinearCombinations.Weil.Singular.RegularFunctions

/-!
# Polynomial forms and normalization classes in Riemann–Roch spaces

The plane Hilbert polynomial counts the contribution of polynomial functions in each large
pole space. Independent classes modulo the coordinate ring increase that dimension, one
for each singular rational point.
-/

@[expose] public section

open MvPolynomial

namespace MaximalLinearCombinations.Weil

variable {E : Type*} [Field E]

/-- Send a polynomial on the affine plane to its rational function on the curve. -/
noncomputable def affineFunctionMap (f : MvPolynomial (Fin 2) E)
    [IsDomain (AffineCoordinateRing f)] :
    MvPolynomial (Fin 2) E →ₐ[E] FractionRing (AffineCoordinateRing f) :=
  (IsScalarTower.toAlgHom E (AffineCoordinateRing f) (FractionRing (AffineCoordinateRing f))).comp
    (Ideal.Quotient.mkₐ E _)

@[simp] theorem affineFunctionMap_equation (f : MvPolynomial (Fin 2) E)
    [IsDomain (AffineCoordinateRing f)] : affineFunctionMap f f = 0 := by
  unfold affineFunctionMap
  change algebraMap (AffineCoordinateRing f) _ (Ideal.Quotient.mk _ f) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self f), map_zero]

private theorem eq_aeval_X {σ : Type*} {K : Type*} [Field K] [Algebra E K]
    (g : MvPolynomial σ E →ₐ[E] K) : g = aeval (fun i => g (X i)) := by
  ext i
  simp

private theorem affine_coordinateRing_regular {f : MvPolynomial (Fin 2) E}
    [IsDomain (AffineCoordinateRing f)] (P : Place E (FractionRing (AffineCoordinateRing f)))
    (hxy : ∀ i, P.v (affineFunctionMap f (X i)) ≤ 1)
    (a : AffineCoordinateRing f) :
    P.v (algebraMap (AffineCoordinateRing f) (FractionRing (AffineCoordinateRing f)) a) ≤ 1 := by
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective a
  change P.v (affineFunctionMap f g) ≤ 1
  simpa only [← eq_aeval_X (affineFunctionMap f), one_pow] using
    (P.aeval_le_pow (fun i => affineFunctionMap f (X i)) le_rfl hxy
      (n := g.totalDegree) (F := g) le_rfl)

/-- Sufficiently large multiples of a pole divisor admit the polynomial functions and
all the independent classes supplied by the singularities. -/
theorem ell_nsmul_ge_of_plane_forms [Finite E]
    {F : MvPolynomial (Fin 3) E} {m : ℕ} (hm : 2 ≤ m) (hF : F.IsHomogeneous m)
    (hf : Irreducible (dehomogenize E F)) (hdegree : (dehomogenize E F).totalDegree = m)
    [IsDomain (AffineCoordinateRing (dehomogenize E F))]
    [Module.Finite (AffineCoordinateRing (dehomogenize E F))
      (integralClosure (AffineCoordinateRing (dehomogenize E F))
        (FractionRing (AffineCoordinateRing (dehomogenize E F))))]
    (H : Divisor E (FractionRing (AffineCoordinateRing (dehomogenize E F))))
    (hH : ∀ P, 0 ≤ H P)
    (hxy : ∀ P i, P.v (affineFunctionMap (dehomogenize E F) (X i)) ≤ WithZero.exp (H P))
    (hfinite : ∀ n : ℕ, FiniteDimensional E (riemannRochSpace (n • H))) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      (m : ℤ) * n + 1 - ((m - 1).choose 2 : ℤ) +
        (Nat.card {p : AffinePoint (dehomogenize E F) // ¬ p.IsNonsingular} : ℤ) ≤
          (ell (n • H) : ℤ) := by
  classical
  let _ := Fintype.ofFinite E
  let f := dehomogenize E F
  let A := AffineCoordinateRing f
  let K := FractionRing A
  let W : Submodule E K := (LinearMap.range (Algebra.linearMap A K)).restrictScalars E
  let t : MvPolynomial (Fin 3) E →ₐ[E] K :=
    (IsScalarTower.toAlgHom E A K).comp (affineFormMap F)
  obtain ⟨x, hint, hind⟩ := exists_independent_integral_functions hf
  obtain ⟨n₀, hn₀⟩ := exists_index_mem_riemannRochSpace_of_regular_off H hH x (fun i P hP => by
    refine P.le_one_of_isIntegral (affine_coordinateRing_regular P (fun j => ?_)) (hint i)
    simpa [hP] using hxy P j)
  refine ⟨max m n₀, fun n hn => ?_⟩
  have hmn := (le_max_left m n₀).trans hn
  have hn' := (le_max_right m n₀).trans hn
  have := hfinite n
  let U : Submodule E K :=
    LinearMap.range (t.toLinearMap.domRestrict (homogeneousSubmodule (Fin 3) E n))
  have hu (P : Place E K) (i : Fin 3) : P.v (t (X i)) ≤ WithZero.exp (H P) := by
    fin_cases i
    · simpa [t, affineFormMap, affineFunctionMap] using hxy P 0
    · simpa [t, affineFormMap, affineFunctionMap] using hxy P 1
    · simpa [t, affineFormMap] using hH P
  have huL : U ≤ riemannRochSpace (n • H) := by
    rintro _ ⟨G, rfl⟩
    refine mem_riemannRochSpace.mpr fun P => ?_
    change P.v (t (G : MvPolynomial (Fin 3) E)) ≤ _
    have hG : (G : MvPolynomial (Fin 3) E).totalDegree ≤ n := G.2.totalDegree_le
    rw [eq_aeval_X t, Finsupp.nsmul_apply, WithZero.exp_nsmul]
    exact P.aeval_le_pow _ (WithZero.one_le_exp_iff.mpr (hH P)) (hu P) hG
  have huW : U ≤ W := by
    rintro _ ⟨G, rfl⟩
    exact ⟨affineFormMap F G, rfl⟩
  have hlin : LinearIndependent E (U.mkQ ∘ x) := by
    apply LinearIndependent.of_comp (Submodule.factor huW)
    simpa [Function.comp_def, Submodule.factor_mk] using hind
  have hd := finrank_add_card_le_of_independent_mod huL (hn₀ n hn') hlin
  have he : (Module.finrank E U : ℤ) = (m : ℤ) * n + 1 - ((m - 1).choose 2 : ℤ) := by
    refine finrank_range_of_plane_equation_eq hm hF (fun h => hf.ne_zero (by simp [h]))
      hmn t.toLinearMap ?_
    intro G hG
    change algebraMap A K (Ideal.Quotient.mk _ (dehomogenize E G)) = 0 ↔ F ∣ G
    rw [map_eq_zero_iff _ (IsFractionRing.injective A K),
      Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact dehomogenize_dvd_iff hF hG hmn hf.ne_zero hdegree
  rw [← he]
  simpa [ell, Nat.card_eq_fintype_card] using (show
    (Module.finrank E U : ℤ) + (Fintype.card {p : AffinePoint f // ¬ p.IsNonsingular} : ℤ) ≤
      (Module.finrank E (riemannRochSpace (n • H)) : ℤ) from by exact_mod_cast hd)

end MaximalLinearCombinations.Weil
