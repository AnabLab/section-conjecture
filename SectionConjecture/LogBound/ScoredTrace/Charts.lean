import SectionConjecture.LogBound.ScoredTrace.Family
import SectionConjecture.LogBound.ScoredTrace.Values

/-!
# Endpoint means on the actual working labels

Lemma 22.4. Compare two readings of a single family. The working event can depend
on both the label and the displacement.
-/

namespace SectionConjecture.LogBound.ScoredTrace

noncomputable section

open Filter Topology MeasureTheory Set
open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation Schanuel.ThermalPrice
open Scored Trace TraceRows

variable {g : ℕ} {r : Region g} {L R M : ℝ}

open JointPlan
open scoped Classical

attribute [local instance] Family.rows Family.left Family.right Family.nx Family.ni Family.nj
variable {n : ℕ} [NeZero n]
  {I : Type} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I] [Nonempty I]
  {p : I → UnitAddTorus (Fin (2 * g))} {K : ℝ}
  {d : Readings (I × UnitAddTorus (Fin g)) n}

/-- The geometric data live on one slice with the embedding
and unused angles fixed. Only active observations must be
realized. The same lifted point works for all angles at a label. -/
structure Aligned (r : Region g) (K L R M : ℝ)
    (p : I → UnitAddTorus (Fin (2 * g))) (d : Readings (I × UnitAddTorus (Fin g)) n) where
  F : Family r L R M n
  x : I → Space g
  w : Winding g
  meets : ∀ᵐ z ∂(tags I).prod (Flags.PhaseTests.law g), z ∈ d.active →
    (x z.1 ∈ r.D ∧ project r.B (x z.1) = p z.1) ∧
    (∃ y ∈ r.C, F.Reads y (d.arc z)) ∧
    F.Reads (x z.1 + r.κ (Trace.angle K (w.radians z.2))) (d.common z)

namespace Family

/-- The normalized score at either observed endpoint is
bounded by the same number as the full internal mean. -/
theorem abs (F : Family r L R M n) {x : Space g} {u : Fin n → ℝ}
    (h : F.Reads x u) : |Volume.score R u| ≤ M := by
  rw [F.score h]
  obtain ⟨a, _, ha, _⟩ := h
  exact (F.T.atlas F.price).bound F.radius F.bound x (F.T.sub a ha)

end Family

namespace Aligned

variable (c : Aligned r K L R M p d)

omit [MeasurableSingletonClass I] [Nonempty I] in
include c in
/-- Bound on the charged function on the entire slice, including
the pairs where the first endpoint is never evaluated. -/
theorem norm_bound (hM : 0 ≤ M) :
    ∀ᵐ z ∂(tags I).prod (Flags.PhaseTests.law g), ‖d.loss R z‖ ≤ 2 * M := by
  filter_upwards [c.meets] with z hz
  rw [Real.norm_eq_abs, abs_of_nonneg (d.nonneg R z)]
  by_cases h : z ∈ d.active
  · obtain ⟨_, ⟨_, _, ha⟩, hb⟩ := hz h
    rw [d.at_work h]
    exact max_le (by linarith [(abs_le.mp (c.F.abs ha)).2, (abs_le.mp (c.F.abs hb)).1])
      (by positivity)
  · rw [d.off h]
    positivity

/-- Recover the trace inequality's two endpoint evaluations.
Unused pairs need only a placeholder in the compact set. -/
def charts : Charts r K L M p (d.loss R) := by
  have aux (z : I × UnitAddTorus (Fin g)) :
      ∃ y ∈ r.C, (∃ t ∈ r.C, c.F.Reads t (d.arc z)) → c.F.Reads y (d.arc z) := by
    by_cases h : ∃ t ∈ r.C, c.F.Reads t (d.arc z)
    · obtain ⟨t, ht, hy⟩ := h
      exact ⟨t, ht, fun _ => hy⟩
    · exact ⟨_, r.nonempty.choose_spec, fun ht => (h ht).elim⟩
  choose y hy hread using aux
  let work := {i | c.x i ∈ r.D ∧ project r.B (c.x i) = p i}
  refine ⟨c.F.T.atlas c.F.price, R, c.F.radius, c.F.bound, work, c.x, fun _ hi => hi,
    y, c.w, ?_⟩
  filter_upwards [c.meets] with z hz
  refine ⟨fun _ => hy z, ?_⟩
  by_cases h : z ∈ d.active
  · obtain ⟨hw, ha, hb⟩ := hz h
    rw [ite_eq_left (show z.1 ∈ work from hw), d.at_work h, c.F.score (hread z ha), c.F.score hb]
    exact le_rfl
  · rw [d.off h]
    split
    · exact le_max_right _ _
    · exact le_rfl

end Aligned

end
end SectionConjecture.LogBound.ScoredTrace
