import SectionConjecture.LogBound.PlaneAnchor.LoopCoordinates
import SectionConjecture.LogBound.PlaneAnchor.PairedBlocks

/-!
# Two readings on the same lifted turn

For trperiod, Lemma `lem:gen`, compute the integrals at the two actual
endpoints in the geometric loop basis and also in the original marking.
The change of coordinates works on the whole logarithmic cover.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneTest.MarkedPlane

open Matrix Filter PlaneAnchor
open OAI.NumberTheory.Transcendence Geo PeriodBounds MarkedSystems GeometricFamilies
open scoped Topology

variable {H : Hall} {n X : Type} [Fintype n] [DecidableEq n]
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    {w : X → ℂ} {a a₀ : X} (P : MarkedPlane H n) (b : P.LoopCoordinates)
    (D : n → PeriodBlock n a w a₀)

local notation "φ" => algebraMap ℚ ℂ

/-- Subdivide the loops on both sheets in the same coordinates. -/
def LoopCoordinates.Turn (N : Matrix n n ℚ) (y : X) (v : ℂ) (s t : H.Mark) : Prop :=
  (b.plane P).Subdivides (k := fun i => (D i).size) s (fun i => (D i).forms y v) ∧
  (b.plane P).Subdivides (k := fun i => (D i).size) t (fun i => (D i).forms y (v + 1)) ∧
  (b.plane P).OneTurn N s t

/-- The open set comes from the analytic terms and is independent of the marks. -/
theorem integrals_of_pieces [Comparison] :
    ∀ᶠ y in 𝓝 a, ∀ v, Puiseux.q v = w y → ∀ s,
      P.Subdivides (k := fun i => (D i).size) s (fun i => (D i).forms y v) →
      P.matrix s = PeriodBlock.integrals D y v := by
  have h := eventually_all.mpr fun i => eventually_all.mpr fun j =>
    eventually_all.mpr fun r => ((D i).expansion j r).formula
  filter_upwards [h] with y hy
  rintro v hv s ⟨L, c, eq, rows⟩
  ext i j
  obtain ⟨row⟩ := rows i
  exact (P.matrix_on s L c eq i j).trans (row.integral j fun r => (hy i j r v hv).1)

/-- Use a single rational matrix for both lifts throughout the chart. -/
theorem LoopCoordinates.turn_readings [BettiMarkingLaws] [Comparison] :
    ∃ R : GL n ℚ, ∀ᶠ y in 𝓝 a, ∀ v, Puiseux.q v = w y →
      ∀ N s t, b.Turn P D N y v s t →
        R.val.map φ * P.matrix s = PeriodBlock.integrals D y v ∧
        R.val.map φ * P.matrix t = PeriodBlock.integrals D y (v + 1) ∧
        PeriodBlock.integrals D y (v + 1) = (1 + N.map φ) * PeriodBlock.integrals D y v := by
  obtain ⟨R, hR⟩ := b.measured P
  refine ⟨R, ?_⟩
  filter_upwards [(b.plane P).integrals_of_pieces D] with y hy
  rintro v hv N s t ⟨hs, ht, e, turn⟩
  have r := hy v hv s hs
  have r' := hy (v + 1) ((Puiseux.q_add_one v).trans hv) t ht
  refine ⟨(hR s).symm.trans r, (hR t).symm.trans r', ?_⟩
  rw [← r, ← r']
  simpa only [Matrix.map_add _ (map_add _), Matrix.map_one _ (map_zero _) (map_one _)] using
    ((b.plane P).matrix_turn (s := s) (t := t) (M := 1 + N) e turn)

end SectionConjecture.LogBound.PlaneTest.MarkedPlane
