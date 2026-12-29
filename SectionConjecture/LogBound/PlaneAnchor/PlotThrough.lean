import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.MarkedSpreads
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PeriodSystem

/-!
# Lift a local family through a prescribed mark

This file proves `plot_through`, lifting the germ of a family of points to a plot through a
prescribed mark, as required in C2.12 of the plan on issue #2721 (issue #3624).
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open Filter Topology

/-- Lift the given family of points to a plot through a prescribed mark,
keeping continuity near zero as well as at zero. Only the germ of the
family of points is specified. -/
theorem plot_through {H : Hall} (u : ℂ → H.Pt) (s : H.Mark) (hs : H.loc s = u 0)
    (hu : ∀ᶠ z in 𝓝 (0 : ℂ), ContinuousAt u z)
    (ha : ∀ a : H.A, AnalyticAt ℂ (fun z => u z a) 0) :
    ∃ p : Plot H, p.pt 0 = s ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), H.loc (p.pt z) = u z ∧ ContinuousAt p.pt z := by
  obtain ⟨e, he, hloc⟩ := H.covering.isLocalHomeomorph s
  have he0 : u 0 ∈ e.target := by
    rw [← hs, hloc]
    exact e.map_source he
  have hut : ∀ᶠ z in 𝓝 (0 : ℂ), u z ∈ e.target :=
    hu.self_of_nhds (e.open_target.mem_nhds he0)
  let v : ℂ → H.Mark := fun z ↦ e.symm (u z)
  have hv : ∀ᶠ z in 𝓝 (0 : ℂ), H.loc (v z) = u z ∧ ContinuousAt v z := by
    filter_upwards [hut, hu] with z hzt hzc
    constructor
    · change H.loc (e.symm (u z)) = u z
      rw [hloc]
      exact e.right_inv hzt
    · exact (e.continuousAt_symm hzt).comp hzc
  let p : Plot H :=
    { pt := v
      cont := hv.self_of_nhds.2
      hol := fun a ↦ (ha a).congr (hv.mono fun z hz ↦
        congrArg (fun x : H.Pt ↦ x a) hz.1.symm) }
  refine ⟨p, ?_, hv⟩
  change e.symm (u 0) = s
  rw [← hs, hloc]
  exact e.left_inv he

end SectionConjecture.LogBound.PlaneAnchor
