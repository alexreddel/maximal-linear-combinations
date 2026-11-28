module

public import MaximalLinearCombinations.Weil.Singular.AffineVanishing
public import MaximalLinearCombinations.Weil.Singular.PlaneRiemann
public import MaximalLinearCombinations.Weil.Singular.RiemannFiniteness
public import MaximalLinearCombinations.Weil.Smooth.PoleDivisor

/-!
# Riemann's inequality for a plane curve

Let `f` be an irreducible affine equation of degree `m ≥ 2` with finite normalization, and let
`H` be an effective divisor of degree `m` bounding the poles of both coordinates. For large `n`,
the forms of degree `n` and one integral function for each of the `S` singular rational affine
points give `ℓ(n H) ≥ m n + 1 - g + S`, where `g = (m - 1) (m - 2) / 2`. Since also
`ℓ(n H) ≤ m n + 1`, this yields Riemann's inequality with parameter `g - S`, and
`2 (g - S) + S ≤ (m - 1) (m - 2)`.
-/

@[expose] public section

open MvPolynomial

namespace MaximalLinearCombinations.Weil

variable {E : Type*} [Field E] [Finite E]

/-- Riemann's inequality with parameter `(m - 1).choose 2 - S` on the function field of an
irreducible affine plane curve of degree `m`, where `S` counts its singular rational affine
points, given an effective divisor of degree `m` bounding the coordinate poles. -/
theorem planeRiemannInequality_of_poleDivisor
    {F : MvPolynomial (Fin 3) E} {m : ℕ} (hm : 2 ≤ m) (hF : F.IsHomogeneous m)
    (hf : Irreducible (dehomogenize E F)) (hdegree : (dehomogenize E F).totalDegree = m)
    [IsDomain (AffineCoordinateRing (dehomogenize E F))]
    [Module.Finite (AffineCoordinateRing (dehomogenize E F))
      (integralClosure (AffineCoordinateRing (dehomogenize E F))
        (FractionRing (AffineCoordinateRing (dehomogenize E F))))]
    (hK : IsFunctionField E (FractionRing (AffineCoordinateRing (dehomogenize E F))))
    (H : Divisor E (FractionRing (AffineCoordinateRing (dehomogenize E F))))
    (hH : ∀ P, 0 ≤ H P) (hHdeg : divisorDeg H = m)
    (hxy : ∀ P i, P.v (affineFunctionMap (dehomogenize E F) (X i)) ≤ WithZero.exp (H P))
    (hx : Transcendental E (affineFunctionMap (dehomogenize E F) (X 1))) :
    ∃ γ : ℕ, (∀ D : Divisor E (FractionRing (AffineCoordinateRing (dehomogenize E F))),
      divisorDeg D + 1 - (γ : ℤ) ≤ (ell D : ℤ)) ∧
      2 * γ + Nat.card {p : AffinePoint (dehomogenize E F) // ¬ p.IsNonsingular} ≤
        (m - 1) * (m - 2) := by
  classical
  let K := FractionRing (AffineCoordinateRing (dehomogenize E F))
  have hfinite (P : Place E K) := P.finiteDimensional_residue hK
  have hprincipal (t : K) (ht : t ≠ 0) :
      ∃ A : Divisor E K, divisorDeg A = 0 ∧ ∀ P, P.v t = WithZero.exp (A P) := by
    refine ⟨-principalDivisor t, ?_, fun P => ?_⟩
    · rw [divisorDeg_neg, divisorDeg_principalDivisor hK ht, neg_zero]
    · rw [Finsupp.neg_apply, principalDivisor_apply hK ht]
      exact P.v_eq_exp_ord ht
  -- A place of positive degree makes every Riemann–Roch space finite-dimensional.
  obtain ⟨P, hP⟩ : ∃ P : Place E K, 0 < P.deg := by
    by_contra! h
    have hdeg : divisorDeg H = 0 := by simp [divisorDeg, Finsupp.sum, fun P => le_zero_iff.mp (h P)]
    omega
  have := hfinite P
  have hfinD (D : Divisor E K) : FiniteDimensional E (riemannRochSpace D) :=
    finiteDimensional_riemannRochSpace_of_principal_degree_zero hprincipal P hP D
  have := hfinD 0
  obtain ⟨n₀, hn₀⟩ := ell_nsmul_ge_of_plane_forms hm hF hf hdegree H hH hxy
    (fun n => hfinD (n • H))
  let S := Nat.card {p : AffinePoint (dehomogenize E F) // ¬ p.IsNonsingular}
  let g := (m - 1).choose 2
  -- The upper bound `ℓ(n₀ H) ≤ m n₀ + 1` shows `S ≤ g`.
  have hSg : S ≤ g := by
    have := hfinD (n₀ • H)
    have hupper := ell_le_divisorDeg_add_one_of_effective (n₀ • H) hfinite (fun Q => by
      rw [Finsupp.nsmul_apply, nsmul_eq_mul]
      exact mul_nonneg (Int.natCast_nonneg _) (hH Q)) (ell_zero_of_isFunctionField hK)
    rw [divisorDeg_nsmul, hHdeg, mul_comm] at hupper
    have hlower : (m : ℤ) * n₀ + 1 - g + S ≤ ell (n₀ • H) := hn₀ n₀ le_rfl
    omega
  refine ⟨g - S, ?_, ?_⟩
  · refine riemannInequality_of_pole_multiples hx H hH (fun P hP => by simpa [hP] using hxy P 1)
      hfinite hprincipal (n₀ := n₀) fun n hn => ⟨hfinD (n • H), ?_⟩
    rw [divisorDeg_nsmul, hHdeg, mul_comm, Nat.cast_sub hSg]
    have h : (m : ℤ) * n + 1 - g + S ≤ ell (n • H) := hn₀ n hn
    linarith
  · have h2g : 2 * g = (m - 1) * (m - 2) := by simpa [Nat.sub_sub] using twice_choose_two (m - 1)
    rw [← h2g]
    omega

end MaximalLinearCombinations.Weil
