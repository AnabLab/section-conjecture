import SectionConjecture.Phase2.IrrationalValues
import SectionConjecture.Phase2.Patching.Geometric
import SectionConjecture.Phase2.TypeTwoPoints

/-!
# A primitive value above an irrational collar level

The value group calculation of §4, `lem:stable-edge-root`, in the notation of
`StableNodes`. Only the restriction to the constants and the level inequalities
are needed. The extension of the geometric function field need not be étale.
-/

namespace SectionConjecture.Phase2

variable {p : ℕ} [Fact p.Prime] {k F : Type} [Field k] [Field F] [Algebra k F]
  [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]

local notation "K₀" => IntermediateField.adjoin F (Kbar k F : Set (Ω F))

attribute [local instance] constantsAlgebra isScalarTower_constants

/-- At a positive irrational level of `u`, the values on any finite extension
of `K₀` are freely generated over the constant values by one value. The two
hypotheses on `U` are the two clauses of `AtCollarLevel`. -/
theorem exists_valueGenerator_of_level [CharZero k] (hF : IsCurveFunctionField k F)
    {W : ValuationSubring (Ω F)}
    (hW : ∀ a : ℚ_[p], ‖a‖ ≤ 1 → algebraMap k (Ω F) (algebraMap ℚ_[p] k a) ∈ W)
    (hp : (p : Ω F)⁻¹ ∉ W) {u : K₀} (hu : (u : Ω F) ∉ Kbar k F)
    {x : ℝ} (hx : 0 < x) (hxi : Irrational x)
    (D : IntermediateField K₀ (Ω F)) [FiniteDimensional K₀ D]
    {U : ValuationSubring (Ω F)} (hc : ∀ c : Kbar k F, (c : Ω F) ∈ U ↔ (c : Ω F) ∈ W)
    (hl : DeepLevels.IsLevel (U.valuation (p : Ω F)) (U.valuation (u : Ω F)) x) :
    ∃ s : D, DeepLevels.IsValueGenerator (Kbar k F)
      (U.valuation.comap (algebraMap D (Ω F))) s := by
  let : IsAlgClosed (Kbar k F) := IsAlgClosure.isAlgClosed k
  let : WeilCurves.FunctionField.IsFunctionField (Kbar k F) D :=
    (isCurveFunctionField_of_finite_adjoin hF D).isFunctionField
  let O := W.comap (algebraMap (Kbar k F) (Ω F))
  have hpO : (p : Kbar k F)⁻¹ ∉ O := by
    intro h
    change algebraMap (Kbar k F) (Ω F) (p : Kbar k F)⁻¹ ∈ W at h
    exact hp (by simpa using h)
  have hT : DeepLevels.HasTorsionValues O (p : Kbar k F) := by
    let : Algebra ℚ_[p] (Kbar k F) :=
      ((algebraMap k (Kbar k F)).comp (algebraMap ℚ_[p] k)).toAlgebra
    have : IsScalarTower ℚ_[p] k (Kbar k F) := .of_algebraMap_eq fun _ ↦ rfl
    have : Algebra.IsAlgebraic ℚ_[p] (Kbar k F) := Algebra.IsAlgebraic.trans ℚ_[p] k _
    exact fun c h ↦ exists_valuation_pow_eq_padic O (fun a ha ↦ hW a ha) h
  have ht : Transcendental (Kbar k F) (algebraMap K₀ D u) := by
    have : IsScalarTower (Kbar k F) D (Ω F) := .of_algebraMap_eq fun _ ↦ rfl
    intro h
    have h' : IsAlgebraic (Kbar k F) (u : Ω F) := h.algebraMap
    exact hu (mem_algebraicClosure_iff.mpr (h'.restrictScalars k))
  have h : DeepLevels.AtLevel O (p : Kbar k F) (algebraMap K₀ D u) x
      (U.valuation.comap (algebraMap D (Ω F))) :=
    ⟨fun c ↦ (U.valuation_le_one_iff _).trans (hc c), by simpa using hl⟩
  exact h.exists_valueGenerator hT hpO ht hx hxi

end SectionConjecture.Phase2
