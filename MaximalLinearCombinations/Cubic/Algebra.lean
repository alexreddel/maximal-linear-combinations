module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# The algebra behind the cubic family

This file contains the computational core of the degree-three construction, stated purely in
terms of field elements.

In coordinates `X₀, X₁, X₂`, a member of the cubic family is the form

`a ρ₀ X₀² X₂ + a ρ₁ X₁² X₀ + a ρ₂ X₂² X₁ + b₀ X₀² X₁ + b₁ X₁² X₂ + b₂ X₂² X₀ - κ X₀ X₁ X₂`,

with `κ = (1 + ρ₀ ρ₁ ρ₂) a + ρ₂ b₀ + ρ₀ b₁ + ρ₁ b₂`, where an automorphism `σ` fixes `a` and
permutes `ρ₀, ρ₁, ρ₂` and `b₀, b₁, b₂` cyclically.  The main result `CubicParams.no_line` says
that such a form cannot vanish identically on any line.

Rather than comparing coefficients in a factorisation, we only use that the form vanishes at a
few explicit points of the line, which avoids the cofactor and treats all lines uniformly:

* a line through no coordinate vertex leads to a norm equation, hence to `ρ₀ ρ₁ ρ₂ = -1`;
* a line through exactly one coordinate vertex leads to a `σ`-fixed root of the polynomial
  `c α³ + 3 c α² + (1 + c) α + 1`, where `c = ρ₀ ρ₁ ρ₂`;
* a coordinate side forces `a = b₀ = 0`.
-/

@[expose] public section

namespace MaximalLinearCombinations

variable {K : Type*} [Field K]

/-- The value at `(x₀, x₁, x₂)` of the cubic with parameters `a`, `ρ` and `b`. -/
def cubicVal (a r₀ r₁ r₂ b₀ b₁ b₂ x₀ x₁ x₂ : K) : K :=
  a * r₀ * x₀ ^ 2 * x₂ + a * r₁ * x₁ ^ 2 * x₀ + a * r₂ * x₂ ^ 2 * x₁ + b₀ * x₀ ^ 2 * x₁ +
      b₁ * x₁ ^ 2 * x₂ + b₂ * x₂ ^ 2 * x₀ -
    ((1 + r₀ * r₁ * r₂) * a + r₂ * b₀ + r₀ * b₁ + r₁ * b₂) * x₀ * x₁ * x₂

/-- Rotating the parameters cyclically rotates the coordinates. -/
theorem cubicVal_rot (a r₀ r₁ r₂ b₀ b₁ b₂ y₀ y₁ y₂ : K) :
    cubicVal a r₁ r₂ r₀ b₁ b₂ b₀ y₀ y₁ y₂ = cubicVal a r₀ r₁ r₂ b₀ b₁ b₂ y₂ y₀ y₁ := by
  unfold cubicVal
  ring

/-- The hypotheses on the parameters of a member of the cubic family. -/
structure CubicParams (σ : K →+* K) (a r₀ r₁ r₂ b₀ b₁ b₂ : K) : Prop where
  σa : σ a = a
  σr₀ : σ r₀ = r₁
  σr₁ : σ r₁ = r₂
  σr₂ : σ r₂ = r₀
  σb₀ : σ b₀ = b₁
  σb₁ : σ b₁ = b₂
  σb₂ : σ b₂ = b₀
  r₀_ne : r₀ ≠ 0
  hc : r₀ * r₁ * r₂ ≠ -1
  hroot : ∀ α : K, σ α = α →
    r₀ * r₁ * r₂ * α ^ 3 + 3 * (r₀ * r₁ * r₂) * α ^ 2 + (1 + r₀ * r₁ * r₂) * α + 1 ≠ 0
  hab : a ≠ 0 ∨ b₀ ≠ 0
  hs : ∃ s : K, s ≠ 0 ∧ s ≠ 1

namespace CubicParams

variable {σ : K →+* K} {a r₀ r₁ r₂ b₀ b₁ b₂ : K}

theorem r₁_ne (P : CubicParams σ a r₀ r₁ r₂ b₀ b₁ b₂) : r₁ ≠ 0 :=
  P.σr₀ ▸ (map_ne_zero σ).mpr P.r₀_ne

theorem r₂_ne (P : CubicParams σ a r₀ r₁ r₂ b₀ b₁ b₂) : r₂ ≠ 0 :=
  P.σr₁ ▸ (map_ne_zero σ).mpr P.r₁_ne

/-- The hypotheses are invariant under cyclic rotation of the parameters. -/
theorem rot (P : CubicParams σ a r₀ r₁ r₂ b₀ b₁ b₂) : CubicParams σ a r₁ r₂ r₀ b₁ b₂ b₀ where
  σa := P.σa
  σr₀ := P.σr₁
  σr₁ := P.σr₂
  σr₂ := P.σr₀
  σb₀ := P.σb₁
  σb₁ := P.σb₂
  σb₂ := P.σb₀
  r₀_ne := P.r₁_ne
  hc := by
    rw [show r₁ * r₂ * r₀ = r₀ * r₁ * r₂ by ring]
    exact P.hc
  hroot := by
    rw [show r₁ * r₂ * r₀ = r₀ * r₁ * r₂ by ring]
    exact P.hroot
  hab := P.hab.imp id fun h => P.σb₀ ▸ (map_ne_zero σ).mpr h
  hs := P.hs

/-- The cubic does not vanish identically on the coordinate side `x₂ = 0`. -/
theorem no_side (P : CubicParams σ a r₀ r₁ r₂ b₀ b₁ b₂)
    (h : ∀ x₀ x₁, cubicVal a r₀ r₁ r₂ b₀ b₁ b₂ x₀ x₁ 0 = 0) : False := by
  obtain ⟨s, hs0, hs1⟩ := P.hs
  have h1 := h 1 1
  have h2 := h 1 s
  simp only [cubicVal] at h1 h2
  have ha : s * (s - 1) * (a * r₁) = 0 := by linear_combination h2 - s * h1
  have ha0 : a = 0 := by
    have := P.r₁_ne
    have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    simpa [hs0, hs1', this] using ha
  have hb0 : b₀ = 0 := by
    rw [ha0] at h1
    linear_combination h1
  exact P.hab.elim (fun h => h ha0) fun h => h hb0

/-- The cubic does not vanish identically on a line through exactly one coordinate vertex. -/
theorem no_line_through_vertex (P : CubicParams σ a r₀ r₁ r₂ b₀ b₁ b₂) {l₁ l₂ : K} (h₁ : l₁ ≠ 0)
    (h₂ : l₂ ≠ 0) (h : ∀ s, cubicVal a r₀ r₁ r₂ b₀ b₁ b₂ s l₂ (-l₁) = 0) : False := by
  obtain ⟨s, hs0, hs1⟩ := P.hs
  have q0 := h 0
  have q1 := h 1
  have q2 := h s
  simp only [cubicVal] at q0 q1 q2
  have hr₀ := P.r₀_ne
  have hr₁ := P.r₁_ne
  have hr₂ := P.r₂_ne
  have Eb : b₁ * l₂ - a * r₂ * l₁ = 0 := by
    have : l₁ * l₂ * (b₁ * l₂ - a * r₂ * l₁) = 0 := by linear_combination -q0
    simpa [h₁, h₂] using this
  have Ea : b₀ * l₂ - a * r₀ * l₁ = 0 := by
    have : s * (s - 1) * (b₀ * l₂ - a * r₀ * l₁) = 0 := by
      linear_combination q2 - s * q1 - (1 - s) * q0
    have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    simpa [hs0, hs1'] using this
  have hA1 : a * l₁ * l₂ * (r₀ * r₁ * r₂) + a * l₁ * l₂ + a * l₂ ^ 2 * r₁ + b₀ * l₁ * l₂ * r₂ +
      b₁ * l₁ * l₂ * r₀ + b₂ * l₁ ^ 2 + b₂ * l₁ * l₂ * r₁ = 0 := by
    linear_combination q1 - Ea - q0
  have ha : a ≠ 0 := by
    rintro rfl
    have hb0 : b₀ = 0 := by simpa [h₂] using Ea
    exact P.hab.elim (fun h => h rfl) fun h => h hb0
  have hr : b₁ * r₀ = b₀ * r₂ := by
    have : (b₁ * r₀ - b₀ * r₂) * l₂ = 0 := by linear_combination r₀ * Eb - r₂ * Ea
    have := (mul_eq_zero.mp this).resolve_right h₂
    linear_combination this
  have Ec : b₂ * r₁ - r₀ * b₁ = 0 := by
    have := congrArg σ hr
    simp only [map_mul, P.σb₁, P.σr₀, P.σb₀, P.σr₂] at this
    linear_combination this
  have hN : r₀ * r₁ * r₂ * l₁ ^ 3 + 3 * (r₀ * r₁ * r₂) * l₁ ^ 2 * (l₂ * r₁) +
      (1 + r₀ * r₁ * r₂) * l₁ * (l₂ * r₁) ^ 2 + (l₂ * r₁) ^ 3 = 0 := by
    have : a * (r₀ * r₁ * r₂ * l₁ ^ 3 + 3 * (r₀ * r₁ * r₂) * l₁ ^ 2 * (l₂ * r₁) +
        (1 + r₀ * r₁ * r₂) * l₁ * (l₂ * r₁) ^ 2 + (l₂ * r₁) ^ 3) = 0 := by
      linear_combination (l₂ * r₁ ^ 2) * hA1 + (-l₁ * l₂ * r₁ * (l₁ + l₂ * r₁)) * Ec +
        (-l₁ * l₂ * r₁ ^ 2 * r₂) * Ea + (-l₁ * r₀ * r₁ * (l₁ + 2 * l₂ * r₁)) * Eb
    exact (mul_eq_zero.mp this).resolve_left ha
  have hd : l₂ * r₁ ≠ 0 := mul_ne_zero h₂ hr₁
  have hd₁ : a * r₀ * r₁ ≠ 0 := mul_ne_zero (mul_ne_zero ha hr₀) hr₁
  have hd₂ : a * r₁ * r₂ ≠ 0 := mul_ne_zero (mul_ne_zero ha hr₁) hr₂
  have hα : σ (b₀ / (a * r₀ * r₁)) = b₀ / (a * r₀ * r₁) := by
    simp only [map_div₀, map_mul, P.σb₀, P.σa, P.σr₀, P.σr₁]
    rw [div_eq_div_iff hd₂ hd₁]
    linear_combination (a * r₁) * hr
  have heq : b₀ / (a * r₀ * r₁) = l₁ / (l₂ * r₁) := by
    rw [div_eq_div_iff hd₁ hd]
    linear_combination r₁ * Ea
  obtain ⟨t, hl⟩ : ∃ t, l₁ = t * (l₂ * r₁) := ⟨l₁ / (l₂ * r₁), (div_mul_cancel₀ _ hd).symm⟩
  have heq' : b₀ / (a * r₀ * r₁) = t := by rw [heq, hl, mul_div_cancel_right₀ _ hd]
  rw [heq'] at hα
  refine P.hroot t hα ?_
  have hpoly : (r₀ * r₁ * r₂ * t ^ 3 + 3 * (r₀ * r₁ * r₂) * t ^ 2 + (1 + r₀ * r₁ * r₂) * t + 1) *
      (l₂ * r₁) ^ 3 = 0 := by
    rw [hl] at hN
    linear_combination hN
  exact (mul_eq_zero.mp hpoly).resolve_right (pow_ne_zero 3 hd)

/-- The cubic does not vanish identically on a line through no coordinate vertex. -/
theorem no_line_off_vertices (P : CubicParams σ a r₀ r₁ r₂ b₀ b₁ b₂) {l₀ l₁ l₂ : K}
    (h₀ : l₀ ≠ 0) (h₁ : l₁ ≠ 0) (h₂ : l₂ ≠ 0)
    (h : ∀ x₀ x₁ x₂, l₀ * x₀ + l₁ * x₁ + l₂ * x₂ = 0 →
      cubicVal a r₀ r₁ r₂ b₀ b₁ b₂ x₀ x₁ x₂ = 0) : False := by
  obtain ⟨s, hs0, hs1⟩ := P.hs
  have hA := h l₁ (-l₀) 0 (by ring)
  have hB := h 0 l₂ (-l₁) (by ring)
  have hC := h (-l₂) 0 l₀ (by ring)
  have hD1 := h l₁ (l₂ - l₀) (-l₁) (by ring)
  have hD2 := h l₁ (s * l₂ - l₀) (-(s * l₁)) (by ring)
  simp only [cubicVal] at hA hB hC hD1 hD2
  have hr₀ := P.r₀_ne
  have hr₁ := P.r₁_ne
  have hr₂ := P.r₂_ne
  have E1 : b₀ * l₁ - a * r₁ * l₀ = 0 := by
    have : l₀ * l₁ * (b₀ * l₁ - a * r₁ * l₀) = 0 := by linear_combination -hA
    simpa [h₀, h₁] using this
  have E2 : b₁ * l₂ - a * r₂ * l₁ = 0 := by
    have : l₁ * l₂ * (b₁ * l₂ - a * r₂ * l₁) = 0 := by linear_combination -hB
    simpa [h₁, h₂] using this
  have E3 : b₂ * l₀ - a * r₀ * l₂ = 0 := by
    have : l₀ * l₂ * (b₂ * l₀ - a * r₀ * l₂) = 0 := by linear_combination -hC
    simpa [h₀, h₂] using this
  have hU : -l₁ * (a * (r₀ * r₁ * r₂) * l₀ * l₁ + a * l₀ * l₁ + 2 * a * l₀ * l₂ * r₁ +
      a * l₁ ^ 2 * r₀ + b₀ * l₀ * l₁ * r₂ - b₀ * l₁ * l₂ + b₁ * l₀ ^ 2 + b₁ * l₀ * l₁ * r₀ +
      b₂ * l₀ * l₁ * r₁) = 0 := by
    have : s * (1 - s) * (-l₁ * (a * (r₀ * r₁ * r₂) * l₀ * l₁ + a * l₀ * l₁ +
        2 * a * l₀ * l₂ * r₁ + a * l₁ ^ 2 * r₀ + b₀ * l₀ * l₁ * r₂ - b₀ * l₁ * l₂ + b₁ * l₀ ^ 2 +
        b₁ * l₀ * l₁ * r₀ + b₂ * l₀ * l₁ * r₁)) = 0 := by
      linear_combination hD2 - s ^ 2 * hD1 + (s ^ 2 - 1) * hA + (s ^ 2 - s ^ 3) * hB
    have hs1' : 1 - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
    exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero hs0 hs1')
  have ha : a ≠ 0 := by
    rintro rfl
    have hb0 : b₀ = 0 := by simpa [h₁] using E1
    exact P.hab.elim (fun h => h rfl) fun h => h hb0
  have hprod : (l₀ + r₀ * l₁) * (l₁ + r₁ * l₂) * (l₂ + r₂ * l₀) = 0 := by
    have : a * l₁ * ((l₀ + r₀ * l₁) * (l₁ + r₁ * l₂) * (l₂ + r₂ * l₀)) = 0 := by
      linear_combination (-l₂) * hU + (-l₁ * l₂ * (l₀ * r₂ - l₂)) * E1 +
        (-l₀ * l₁ * (l₀ + l₁ * r₀)) * E2 + (-l₁ ^ 2 * l₂ * r₁) * E3
    exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero ha h₁)
  have hu0 : (b₀ + a * r₀ * r₁) * l₁ = a * r₁ * (l₀ + r₀ * l₁) := by linear_combination E1
  have hu1 : (b₁ + a * r₁ * r₂) * l₂ = a * r₂ * (l₁ + r₁ * l₂) := by linear_combination E2
  have hu2 : (b₂ + a * r₂ * r₀) * l₀ = a * r₀ * (l₂ + r₂ * l₀) := by linear_combination E3
  -- `σ` permutes the three quantities `bᵢ + a rᵢ rᵢ₊₁`, so if one vanishes, all do
  have f01 : b₀ + a * r₀ * r₁ = 0 → b₁ + a * r₁ * r₂ = 0 := fun e => by
    simpa only [map_add, map_mul, map_zero, P.σb₀, P.σa, P.σr₀, P.σr₁] using congrArg σ e
  have f12 : b₁ + a * r₁ * r₂ = 0 → b₂ + a * r₂ * r₀ = 0 := fun e => by
    simpa only [map_add, map_mul, map_zero, P.σb₁, P.σa, P.σr₁, P.σr₂] using congrArg σ e
  have f20 : b₂ + a * r₂ * r₀ = 0 → b₀ + a * r₀ * r₁ = 0 := fun e => by
    simpa only [map_add, map_mul, map_zero, P.σb₂, P.σa, P.σr₂, P.σr₀] using congrArg σ e
  obtain ⟨e0, e1, e2⟩ :
      b₀ + a * r₀ * r₁ = 0 ∧ b₁ + a * r₁ * r₂ = 0 ∧ b₂ + a * r₂ * r₀ = 0 := by
    rcases mul_eq_zero.mp hprod with h01 | h2'
    · rcases mul_eq_zero.mp h01 with h0' | h1'
      · rw [h0', mul_zero] at hu0
        have e0 := (mul_eq_zero.mp hu0).resolve_right h₁
        exact ⟨e0, f01 e0, f12 (f01 e0)⟩
      · rw [h1', mul_zero] at hu1
        have e1 := (mul_eq_zero.mp hu1).resolve_right h₂
        exact ⟨f20 (f12 e1), e1, f12 e1⟩
    · rw [h2', mul_zero] at hu2
      have e2 := (mul_eq_zero.mp hu2).resolve_right h₀
      exact ⟨f20 e2, f01 (f20 e2), e2⟩
  have k0 : l₀ + r₀ * l₁ = 0 := by
    rw [e0, zero_mul] at hu0
    exact (mul_eq_zero.mp hu0.symm).resolve_left (mul_ne_zero ha hr₁)
  have k1 : l₁ + r₁ * l₂ = 0 := by
    rw [e1, zero_mul] at hu1
    exact (mul_eq_zero.mp hu1.symm).resolve_left (mul_ne_zero ha hr₂)
  have k2 : l₂ + r₂ * l₀ = 0 := by
    rw [e2, zero_mul] at hu2
    exact (mul_eq_zero.mp hu2.symm).resolve_left (mul_ne_zero ha hr₀)
  have hfin : (1 + r₀ * r₁ * r₂) * l₀ = 0 := by
    linear_combination k0 - r₀ * k1 + r₀ * r₁ * k2
  have hc := (mul_eq_zero.mp hfin).resolve_right h₀
  exact P.hc (by linear_combination hc)

/-- **The cubic vanishes identically on no line.** -/
theorem no_line (P : CubicParams σ a r₀ r₁ r₂ b₀ b₁ b₂) {l₀ l₁ l₂ : K}
    (hl : ¬(l₀ = 0 ∧ l₁ = 0 ∧ l₂ = 0))
    (h : ∀ x₀ x₁ x₂, l₀ * x₀ + l₁ * x₁ + l₂ * x₂ = 0 →
      cubicVal a r₀ r₁ r₂ b₀ b₁ b₂ x₀ x₁ x₂ = 0) : False := by
  by_cases h₀ : l₀ = 0 <;> by_cases h₁ : l₁ = 0 <;> by_cases h₂ : l₂ = 0
  · exact hl ⟨h₀, h₁, h₂⟩
  · exact P.no_side fun x₀ x₁ => h x₀ x₁ 0 (by rw [h₀, h₁]; ring)
  · refine P.rot.rot.no_side fun y₀ y₁ => ?_
    rw [cubicVal_rot, cubicVal_rot]
    exact h y₁ 0 y₀ (by rw [h₀, h₂]; ring)
  · exact P.no_line_through_vertex h₁ h₂ fun s => h s l₂ (-l₁) (by rw [h₀]; ring)
  · refine P.rot.no_side fun y₀ y₁ => ?_
    rw [cubicVal_rot]
    exact h 0 y₀ y₁ (by rw [h₁, h₂]; ring)
  · refine P.rot.no_line_through_vertex h₂ h₀ fun s => ?_
    rw [cubicVal_rot]
    exact h (-l₂) s l₀ (by rw [h₁]; ring)
  · refine P.rot.rot.no_line_through_vertex h₀ h₁ fun s => ?_
    rw [cubicVal_rot, cubicVal_rot]
    exact h l₁ (-l₀) s (by rw [h₂]; ring)
  · exact P.no_line_off_vertices h₀ h₁ h₂ h

end CubicParams

end MaximalLinearCombinations
