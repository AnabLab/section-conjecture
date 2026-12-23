import SectionConjecture.LogBound.TraceRows.Average
import SectionConjecture.LogBound.TraceRows.Grid

/-!
# Any compact lift of the actual working point suffices

Lemma 22.4. The lift used to evaluate the chart is allowed
to differ from the standard lift in the trace formula.
-/

namespace SectionConjecture.LogBound.TraceRows

noncomputable section

open MeasureTheory Set Trace JointPlan
open scoped Classical
variable {g m : ℕ} {r : Region g} {K L M : ℝ}
  {I : Type} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I] [Nonempty I]
  {p : I → UnitAddTorus (Fin (2 * g))}
  {f : I × UnitAddTorus (Fin g) → ℝ}

/-- Sufficient geometric data at the actual labelled points,
with all remaining complex parameters fixed. The real lift of
a working point can be any representative on the compact set.
F is the atlas of the internal mean on both lists. -/
structure Charts (r : Region g) (K L M : ℝ)
    (p : I → UnitAddTorus (Fin (2 * g))) (f : I × UnitAddTorus (Fin g) → ℝ) where
  F : Atlas r.B {x | x ∈ r.U ∧ r.b x < L}
  R : ℝ
  pos : 0 < R
  bound : ∀ z, ∀ i, |((F.chart z).sheet i).value z| ≤ R * M
  work : Set I
  x : I → Space g
  good : ∀ i ∈ work, x i ∈ r.D ∧ project r.B (x i) = p i
  y : I × UnitAddTorus (Fin g) → Space g
  w : Winding g
  cost : ∀ᵐ z ∂(tags I).prod (Flags.PhaseTests.law g),
    (z.1 ∈ work → y z ∈ r.C) ∧
    f z ≤ if z.1 ∈ work then max (F.value R (y z) -
      F.value R (x z.1 + r.κ (Trace.angle K (w.radians z.2)))) 0 else 0

namespace Charts

variable (c : Charts r K L M p f)

omit [Nonempty I] [MeasurableSingletonClass I] in
/-- Independence of the chosen lift, even at the perturbed point. -/
theorem representative {z : Space g} {i : I} (hi : i ∈ c.work)
    (hz : project r.B z = p i) (u : Space g) :
    c.F.value c.R (c.x i + u) = c.F.value c.R (z + u) := by
  have hs : ∀ n x, x + period r.B n ∈ {x | x ∈ r.U ∧ r.b x < L} ↔
      x ∈ {x | x ∈ r.U ∧ r.b x < L} := by
    intro n x
    simp only [mem_ofPred, r.depth.invariant]
    exact and_congr_right fun hx => by rw [r.depth.periodic n x hx]
  obtain ⟨n, hn⟩ := differs r.B (hz.trans (c.good i hi).2.symm)
  rw [← hn, add_right_comm]
  exact c.F.periodic c.R hs n (z + u)

include c in
/-- Reindex by the true fibre at the current embedding and
apply the trace inequality to the full set of labels. -/
theorem slice (hm : 0 < m) (hp : Grid m p) :
    Slice r m K L M ((tags I).prod (Flags.PhaseTests.law g)) f := by
  obtain ⟨a, e, he⟩ := enumerate r.B hm hp
  let T : Internal r.B r.D r.U r.b L M m :=
    { F := c.F
      R := c.R
      pos := c.pos
      bound := c.bound
      a := a
      good := e.symm ⁻¹' c.work
      compact := by
        intro i hi
        have hq := c.good (e.symm i) hi
        have h := he (e.symm i)
        rw [e.apply_symm_apply] at h
        obtain ⟨n, hn⟩ := differs r.B (h.trans hq.2.symm)
        exact ⟨n, hn.symm ▸ hq.1⟩ }
  refine Or.inr ⟨T, Prod.map e c.w.radians, c.y, c.w.full e, ?_⟩
  filter_upwards [c.cost] with z hz
  have hi : e z.1 ∈ T.good ↔ z.1 ∈ c.work := by
    change e.symm (e z.1) ∈ c.work ↔ _
    rw [e.symm_apply_apply]
  refine ⟨fun h => hz.1 (hi.mp h), hz.2.trans_eq ?_⟩
  simp only [Internal.error, Trace.loss, Prod.map_fst, Prod.map_snd]
  rw [if_congr hi.symm rfl rfl]
  split_ifs with h
  · rw [c.representative (hi.mp h) (he z.1)]
  · rfl

end Charts

end
end SectionConjecture.LogBound.TraceRows
