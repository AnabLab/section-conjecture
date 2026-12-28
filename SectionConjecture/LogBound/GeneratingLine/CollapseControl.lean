import SectionConjecture.LogBound.GeneratingLine.TwoAxes
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Bringing the prescribed loops back to their original coordinates

Both auxiliary coordinates are constant one on the target loops.
Uniform continuity on a compact neighbourhood controls the products
on all the approximating loops at once.
-/

set_option autoImplicit false
noncomputable section
open scoped unitInterval
open Metric

namespace SectionConjecture.LogBound.SeedEstimates.GeneratingLine.TwoAxes

variable {ι : Type} (z : ι → Bool)

theorem continuous_up : Continuous (up (F := ℂ) z) := by
  refine continuous_pi fun i => ?_
  cases i with
  | inl => exact continuous_const
  | inr i =>
    cases h : z i
    · simpa [up, h] using (continuous_apply i : Continuous fun x : ι → ℂ => x i)
    · simp [up, h, continuous_const]

theorem continuous_collapse : Continuous (collapse (F := ℂ) z) := by
  refine continuous_pi fun i => ?_
  cases h : z i
  · simpa [collapse, h] using
      (continuous_apply (Sum.inr (α := Bool) i) : Continuous fun x : Bool ⊕ ι → ℂ => x (.inr i))
  · simp only [collapse, h, ↓reduceIte]
    exact ((continuous_apply left).mul (continuous_apply (Sum.inr (α := Bool) i)) :
        Continuous fun x : Bool ⊕ ι → ℂ => x left * x (.inr i))

variable {F : Type} [Field F] [Algebra F ℂ] {c : ι → F}
    {J : Type} (γ : J → Path (algebraMap F ℂ ∘ c) (algebraMap F ℂ ∘ c))

def track (j : J) : Path (algebraMap F ℂ ∘ center c) (algebraMap F ℂ ∘ center c) where
  toFun t := center (γ j t)
  continuous_toFun := by
    refine continuous_pi fun i => ?_
    cases i with
    | inl => exact continuous_const
    | inr i => exact (continuous_apply i).comp (γ j).continuous
  source' := by
    rw [(γ j).source]
    funext i
    cases i <;> simp [center]
  target' := by
    rw [(γ j).target]
    funext i
    cases i <;> simp [center]

variable [Fintype ι] [Finite J]

/-- One tolerance for the finite list of tracks. The two extra values
must stay nonzero so that the new denominator does not vanish. -/
theorem collapse_control {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ j t (y : Bool ⊕ ι → ℂ),
      ‖y - track γ j t‖ < δ →
      (∀ a, y (.inl a) ≠ 0) ∧ ‖collapse z y - γ j t‖ < ε := by
  let K : Set (Bool ⊕ ι → ℂ) := ⋃ j, Set.range (track γ j)
  have hc : IsCompact K := isCompact_iUnion fun j => isCompact_range (track γ j).continuous
  have hu := (hc.cthickening (r := 1)).uniformContinuousOn_of_continuous
    (continuous_collapse z).continuousOn
  obtain ⟨δ, hδ, near⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
  refine ⟨min δ 1, lt_min hδ zero_lt_one, ?_⟩
  intro j t y h
  constructor
  · intro a he
    have h₀ := lt_of_le_of_lt (norm_le_pi_norm (y - track γ j t) (.inl a)) (lt_min_iff.mp h).2
    change ‖y (.inl a) - 1‖ < 1 at h₀
    simp [he] at h₀
  rw [← dist_eq_norm] at h
  have hm : track γ j t ∈ K := Set.mem_iUnion.mpr ⟨j, t, rfl⟩
  have close := near y (mem_cthickening_of_dist_le y _ 1 K hm (le_of_lt (lt_min_iff.mp h).2))
    (track γ j t) (mem_cthickening_of_dist_le _ _ 1 K hm (by simp)) (lt_min_iff.mp h).1
  have eq : collapse z (track γ j t) = γ j t := by
    change collapse z (center (γ j t)) = _
    funext i
    cases h : z i <;> simp [collapse, center, left, h]
  rwa [eq, dist_eq_norm] at close

end SectionConjecture.LogBound.SeedEstimates.GeneratingLine.TwoAxes
