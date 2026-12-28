import SectionConjecture.LogBound.JointPlan.Centres.OnGrid
/-!
# A common grid for issued pages and marked probes

The raw sheet and the limit exponent are chosen before the layer and the
stage. The issued page takes its antidiagonal from the raw sheet. The probe
uses the marked layer on the very same nodes.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid Filter Topology
open Active Active.Stage

namespace GridInputs

variable {V : Flags.Survey} {sch : V.Schedule} {u v : ℕ → ℕ}

/-- Retain the raw representatives in the generic grid construction of
`JointPlan.Frame.sampled_of_layer`, together with the soundness of the
marked probe at every site of the requested square. -/
theorem Input.exists_issued_grid (Q : Input sch) (hu : ∀ i, u i = sch.scale i ^ 2)
    (B : Scales.Band) {E : Set ℝ} (hE : E.Countable) :
    ∃ (W : ∀ i, LocalScale (Q.engine i).arena) (s : ℝ), s ∈ Active.interval B ∧ s ∉ E ∧ Q.Represents W ∧
      ∀ σ : ℕ → ℝ, Tendsto σ Q.Z.U (𝓝 s) →
      ∀ {N P : ℕ} {vr : Grid.Rates} (G : Layer Q N vr), P + 1 ≤ N →
      ∀ c : ℕ, 1 ≤ c → ∀ (U : Ultrafilter (Stage u v c))
        (hU : Tendsto Stage.world U.toFilter World.good),
        indices hU = Q.Z.U → PreservesZero U Q.Z.U →
        ∀ᶠ q in U.toFilter, let : World := q.world
          q.read σ ∈ Active.interval B ∧
          ∃ m : GridSystem (value u q.i) (Q.arenaAt q.i) c,
            m.W = Q.sheetAt W q.i ∧ m.Generic (sample σ q.i) ∧
            ∀ j, Grid.In P j →
              m.Sound (I := Unit) (cellAt (Q.sheetAt G.sheet q.i) j) (m.node j) := by
  obtain ⟨W, s, hs, avoid, rep, grids⟩ := Q.exists_on_grid (v := v) hu B hE
  exact ⟨W, s, hs, avoid, rep, fun σ hσ _ _ _ G hP => grids σ hσ G hP⟩

end GridInputs
end SectionConjecture.LogBound
