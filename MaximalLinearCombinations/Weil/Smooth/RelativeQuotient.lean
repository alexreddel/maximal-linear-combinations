module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Quotients of nested subspaces

For subspaces `X ≤ Y` of a vector space `V` we write `Y / X` for the quotient
`Y ⧸ X.comap Y.subtype`.  The dimensions of such quotients add up along chains
`X ≤ W ≤ Y`: `dim Y/X = dim Y/W + dim W/X`.  This is the bookkeeping behind the
repartition argument for the Riemann–Roch theorem.
-/

@[expose] public section

namespace MaximalLinearCombinations.Weil

variable {E V : Type*} [Field E] [AddCommGroup V] [Module E V]

/-- The quotient `Y / X` of nested subspaces, as a type. -/
abbrev RelQuot (X Y : Submodule E V) := Y ⧸ X.comap Y.subtype

/-- The natural surjection `Y / X → Y / W` for `X ≤ W`. -/
noncomputable def relQuotMap {X W Y : Submodule E V} (hXW : X ≤ W) :
    RelQuot X Y →ₗ[E] RelQuot W Y :=
  Submodule.mapQ _ _ LinearMap.id (Submodule.comap_mono hXW)

theorem relQuotMap_surjective {X W Y : Submodule E V} (hXW : X ≤ W) :
    Function.Surjective (relQuotMap (Y := Y) hXW) := by
  intro z
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  exact ⟨Submodule.Quotient.mk y, rfl⟩

/-- The natural injection `W / X → Y / X` for `W ≤ Y`. -/
noncomputable def relQuotIncl {X W Y : Submodule E V} (hWY : W ≤ Y) :
    RelQuot X W →ₗ[E] RelQuot X Y :=
  Submodule.mapQ _ _ (Submodule.inclusion hWY) (fun w hw => by
    simpa [Submodule.mem_comap] using hw)

theorem relQuotIncl_injective {X W Y : Submodule E V} (hWY : W ≤ Y) :
    Function.Injective (relQuotIncl (X := X) hWY) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro z hz
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  have h : (relQuotIncl (X := X) hWY) (Submodule.Quotient.mk w) =
      Submodule.Quotient.mk (Submodule.inclusion hWY w) := rfl
  rw [h, Submodule.Quotient.mk_eq_zero] at hz
  rw [Submodule.Quotient.mk_eq_zero]
  simpa [Submodule.mem_comap] using hz

theorem range_relQuotIncl {X W Y : Submodule E V} (hXW : X ≤ W) (hWY : W ≤ Y) :
    LinearMap.range (relQuotIncl (X := X) hWY) = LinearMap.ker (relQuotMap (Y := Y) hXW) := by
  ext z
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ u
    rw [LinearMap.mem_ker, ← hu]
    change Submodule.Quotient.mk (Submodule.inclusion hWY w) = (0 : RelQuot W Y)
    rw [Submodule.Quotient.mk_eq_zero]
    simp [Submodule.mem_comap]
  · intro hy
    rw [LinearMap.mem_ker] at hy
    change Submodule.Quotient.mk y = (0 : RelQuot W Y) at hy
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at hy
    exact ⟨Submodule.Quotient.mk ⟨y, hy⟩, rfl⟩

/-- Dimensions of quotients add up along a chain `X ≤ W ≤ Y`. -/
theorem finrank_relQuot_chain {X W Y : Submodule E V} (hXW : X ≤ W) (hWY : W ≤ Y)
    [FiniteDimensional E (RelQuot X Y)] :
    FiniteDimensional E (RelQuot W Y) ∧ FiniteDimensional E (RelQuot X W) ∧
      Module.finrank E (RelQuot X Y) =
        Module.finrank E (RelQuot W Y) + Module.finrank E (RelQuot X W) := by
  have h1 : FiniteDimensional E (RelQuot W Y) :=
    Module.Finite.of_surjective _ (relQuotMap_surjective (Y := Y) hXW)
  have h2 : FiniteDimensional E (RelQuot X W) :=
    Module.Finite.of_injective _ (relQuotIncl_injective (X := X) hWY)
  refine ⟨h1, h2, ?_⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker (relQuotMap (Y := Y) hXW)
  rw [LinearMap.range_eq_top.mpr (relQuotMap_surjective hXW), finrank_top,
    ← range_relQuotIncl hXW hWY,
    LinearMap.finrank_range_of_inj (relQuotIncl_injective hWY)] at hrn
  exact hrn.symm

/-- The reverse direction: finiteness of the two pieces gives finiteness of `Y / X`. -/
theorem finiteDimensional_relQuot_of_chain {X W Y : Submodule E V} (hXW : X ≤ W) (hWY : W ≤ Y)
    [FiniteDimensional E (RelQuot W Y)] [FiniteDimensional E (RelQuot X W)] :
    FiniteDimensional E (RelQuot X Y) := by
  have hrn := LinearMap.rank_range_add_rank_ker (relQuotMap (Y := Y) hXW)
  refine Module.rank_lt_aleph0_iff.mp ?_
  rw [← hrn, ← range_relQuotIncl hXW hWY]
  exact Cardinal.add_lt_aleph0
    ((Submodule.rank_le _).trans_lt (Module.rank_lt_aleph0_iff.mpr inferInstance))
    (Module.rank_lt_aleph0_iff.mpr inferInstance)

end MaximalLinearCombinations.Weil
