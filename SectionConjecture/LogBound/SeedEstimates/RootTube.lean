import SectionConjecture.LogBound.SeedEstimates.ActiveArguments
import SectionConjecture.LogBound.SeedEstimates.FullArguments
import Mathlib.Topology.MetricSpace.Thickening

/-!
# A tube for all phases of a wire

The two active roots vary in a fixed neighbourhood of their torus.
All full arguments stay strictly within the convergence radii, and
the logarithmic depth at the cusp increases by at most one.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter
open Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter Puiseux MarkedCharts MovingGates
open scoped Grid Alphabet Topology

variable {L : TensorBand} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ} (p : Wire L ℓ σ)

theorem annular (room : p.Room) (θ : Spin) : Annular p.radii (p.palette θ) := by
  intro j
  constructor
  · apply norm_pos_iff.mp
    rw [palette, norm_tint]
    exact rad_pos ..
  rw [palette, norm_tint, p.norm_radii, rad, rad, Real.exp_lt_exp, neg_lt_neg_iff,
    div_lt_div_iff_of_pos_right (by positivity)]
  exact room j

theorem palette_depths (θ : Spin) : p.depths (p.palette θ) = p.W := by
  funext j
  rw [depths, palette, norm_tint, rad, Real.log_exp, neg_mul_neg,
    mul_div_cancel₀ _ (by positivity)]

private def zone : Set (Bool → ℂ) :=
  {x | Annular p.radii (p.extend x) ∧
    p.depths (p.extend x) (p.s.ι none) < ℓ.S false + 1}

private lemma open_zone : IsOpen p.zone := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have ct (j : p.A) : ContinuousAt (fun y => p.extend y j) x :=
    (continuous_apply j).continuousAt.comp p.extend_continuous.continuousAt
  have good : ∀ᶠ y in 𝓝 x, Annular p.radii (p.extend y) := by
    apply eventually_all.mpr
    intro j
    exact ((ct j).eventually_ne (hx.1 j).1).and
      ((ct j).norm.eventually (gt_mem_nhds (hx.1 j).2))
  have hd : ContinuousAt (fun y => p.depths (p.extend y) (p.s.ι none)) x :=
    continuousAt_const.mul ((ct _).norm.log (norm_ne_zero_iff.mpr (hx.1 _).1))
  exact good.and (hd.eventually (gt_mem_nhds hx.2))

/-- Uniform in both phases, before choosing labels and widths. -/
theorem tube (room : p.Room) :
    ∃ r > 0, ∀ (θ : Spin) (x : Bool → ℂ), dist x (Puiseux.tint ℓ.e ℓ.S θ) ≤ r →
      Annular p.radii (p.extend x) ∧ p.depths (p.extend x) (p.s.ι none) ≤ ℓ.S false + 1 := by
  have h : Set.range (Puiseux.tint ℓ.e ℓ.S) ⊆ p.zone := by
    rintro _ ⟨θ,rfl⟩
    rw [zone, Set.mem_ofPred, p.extend_tint, p.palette_depths, ← p.cusp, p.scale]
    exact ⟨p.annular room θ, lt_add_one _⟩
  obtain ⟨r,hr,sub⟩ := (isCompact_range (continuous_roots ℓ)).exists_cthickening_subset_open
    p.open_zone h
  refine ⟨r, hr, fun θ x hx => ?_⟩
  have hh := sub (Metric.mem_cthickening_of_dist_le x _ _ _ (Set.mem_range_self θ) hx)
  exact ⟨hh.1,hh.2.le⟩

end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire
