import SectionConjecture.LogBound.BoundaryCosts.Coordinates

/-!
# Discrepancies with a square-integrable excess

Use [M]'s L² estimates directly on the common private phase law.
The deterministic allowance is counted once in each factor.
-/

namespace SectionConjecture.LogBound.BoundaryCosts

noncomputable section

open Filter Topology MeasureTheory OAI.Analysis.Harmonic
open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit ShiftedLattice CAT
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost
open Construction JointPlan Flags Flags.PhaseTests
open VolumeComparison HodgeBounds.DiagramBounds
open ProductDisks

local instance : InterpolationSystem := recovery.sky

variable {r : Regime} {d P : ℕ} {k ε : ℝ}

variable {c e : ℝ}

/-- A moving discrepancy on the whole root cover, with its
boundary angle. Its excess estimate is used with no change in
the normalized distance. -/
theorem moving (f : UnitAddTorus (Fin d) × Circle → ℝ) (hf : Continuous f)
    (hn : ∀ x, 0 ≤ f x) (hc : 0 ≤ c)
    (he : Excess ((law d).prod circleMeasure) f c e) :
    ∃ v : Motion d, v.rms ≤ c + e ∧ ∀ x, v.error (v.roots.read x) = f x := by
  let F := f ∘ Prod.map phases id
  have hi := (he.pull law_angles).integral_sq hc
    (hf.measurable.comp law_angles.measurable).aestronglyMeasurable
    (fun _ => hn _)
  refine ⟨⟨d, entire d, F, fun _ => hn _, hi.1⟩, ?_, ?_⟩
  · exact Real.sqrt_le_iff.mpr ⟨add_nonneg hc he.nonneg, hi.2⟩
  · exact fun x => congrArg f (recover x)

/-- The scalar discrepancy on the same cover. The additional
circle used for the moving point plays no role. -/
theorem constant (f : UnitAddTorus (Fin d) → ℝ) (hf : Continuous f)
    (hn : ∀ x, 0 ≤ f x) (hc : 0 ≤ c)
    (he : Excess (law d) f c e) :
    ∃ v : ProductDisks.Scalar d, v.rms ≤ c + e ∧
      ∀ x, v.error (v.roots.read x).1 = f x.1 := by
  let F := f ∘ phases
  have hi := (he.pull law_phases).integral_sq hc
    (hf.measurable.comp law_phases.measurable).aestronglyMeasurable
    (fun _ => hn _)
  refine ⟨⟨d, entire d, F, fun _ => hn _, hi.1⟩, ?_, ?_⟩
  · exact Real.sqrt_le_iff.mpr ⟨add_nonneg hc he.nonneg, hi.2⟩
  · exact fun x => congrArg f (congrArg Prod.fst (recover x))

end
end SectionConjecture.LogBound.BoundaryCosts
