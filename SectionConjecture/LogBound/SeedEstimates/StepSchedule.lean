import SectionConjecture.LogBound.SeedEstimates.StepDisplacement

/-!
# The elementary comparison on the actual replica schedule

The angular tolerance is chosen before the replica. Only the
eventual set of cloud indices depends on the replica.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter MatrixApprox
open Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter Puiseux MarkedCharts MovingGates
open scoped Grid Alphabet Topology Matrix.Norms.L2Operator

variable {k η : ℝ} {B : Type} [Fintype B] {ι : B → Type} [∀ z, Finite (ι z)]
    {N : ℕ} {R : B → ℕ → Type} {p : Plan R N}
    {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    (r : Family ι p ℓ σ) (a : ThermalData k)

theorem scale_top (hk : 1 < k) (n : ℕ) :
    Tendsto (fun i => signal k n / a.c.pod.b.t i) a.c.pod.b.U atTop := by
  refine tendsto_atTop.2 fun x => ?_
  have ht := VolumeComparison.tick_tendsto.mul_const x
  rw [zero_mul] at ht
  filter_upwards [a.c.free (ht.eventually (ge_mem_nhds (signal_pos hk n)))] with i hi
  rw [a.c.tick, le_div_iff₀' (VolumeComparison.tick_pos i)]
  exact hi

theorem tone_scale (hk : 1 < k) (he : 0 < η) (n : ℕ) :
    ∀ᶠ i in a.c.pod.b.U,
      let D := signal k n / a.c.pod.b.t i
      let d := TensorBand.tone k η n i
      (η / k) * D ≤ d ∧ (d : ℝ) ≤ (2 * η / k) * D := by
  filter_upwards [a.c.free (ModeEstimates.tones_step hk he n)] with i hi
  dsimp only
  rw [a.c.tick, ← mul_div_assoc, ← mul_div_assoc, div_le_iff₀' (VolumeComparison.tick_pos i),
    le_div_iff₀' (VolumeComparison.tick_pos i), div_mul_eq_mul_div, mul_div_assoc,
    div_mul_eq_mul_div, mul_div_assoc]
  exact ⟨hi.1,hi.2.le⟩

private lemma common_tolerance {Z : Type} [Finite Z] (δ : Z → ℝ) (h : ∀ z, 0 < δ z) :
    ∃ ε > 0, ∀ z, ε ≤ δ z := by
  have H : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ z, ε ≤ δ z :=
    eventually_all.mpr fun z => (ge_mem_nhds (h z) : ∀ᶠ ε in 𝓝 0, ε ≤ δ z).filter_mono
      nhdsWithin_le_nhds
  have pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  exact (pos.and H).exists

/-- A common norm exponent and phase tolerance for a finite family of
wires, with no nonemptiness assumption. -/
theorem step_schedule (hk : 1 < k) (he : 0 < η) (room : ∀ z, (r z).Room) :
    ∃ H ≥ 0, ∀ s : ℝ, 0 < s → ∀ K : ℝ, ∃ δ > 0, ∀ n : ℕ, ∀ᶠ i in a.c.pod.b.U,
      let D := signal k n / a.c.pod.b.t i
      1 ≤ D ∧ ∀ z θ φ, dist θ φ ≤ δ →
        (r z).StepBound H D s K (TensorBand.tone k η n i) θ φ := by
  have hk0 := zero_lt_one.trans hk
  choose H hH move using fun z => (r z).displacement (room z)
    (show 0 < η / k by positivity) (show 0 < 2 * η / k by positivity)
  obtain ⟨C,hC⟩ := (Set.finite_range H).bddAbove
  refine ⟨max C 0, le_max_right .., fun s hs K => ?_⟩
  choose δ hδ close using fun z => move z s hs K
  obtain ⟨ε,hε,small⟩ := common_tolerance δ hδ
  refine ⟨ε,hε,fun n => ?_⟩
  have top := scale_top a hk n
  filter_upwards [top.eventually (eventually_ge_atTop 1), tone_scale a hk he n,
    top.eventually (eventually_all.mpr close)] with i hD hd hi
  refine ⟨hD, fun z θ φ near X _ _ ρ u v => ?_⟩
  have b := hi z _ hd.1 hd.2 θ φ (near.trans (small z)) ρ u v
  have pay := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    ((hC (Set.mem_range_self z)).trans (le_max_left C 0)) (zero_le_one.trans hD))
  exact ⟨b.1.trans pay, b.2.1.trans pay, b.2.2⟩

end SectionConjecture.LogBound.SeedEstimates.ArchSlice
