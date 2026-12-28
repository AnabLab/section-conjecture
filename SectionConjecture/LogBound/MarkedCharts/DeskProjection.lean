import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.MarkedSpreads
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Polarizations.BettiTransport
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.ClosingPaths

/-!
# Projecting the auxiliary line to the desk

Trmark 189–211. A horizontal frame is registered on the auxiliary
section of an additional line. The realization may choose any lift
from that line to the original desk. Its restriction to the marked
auxiliary section determines the projection on the entire marked line,
including the integral transport at arbitrary ordered endpoints.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.MarkedCharts.DeskProjection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems

variable {J D : Hall} (C : Cage J)

/-- The projection through the two distinguished marks. -/
def projection : Pass C.W J :=
  C.baseHom_anchored.exists_pointed.choose

theorem projection_hom : (projection C).toHom = C.baseHom :=
  C.baseHom_anchored.exists_pointed.choose_spec.1

theorem projection_zero : (projection C).lift C.W.zero = J.zero :=
  C.baseHom_anchored.exists_pointed.choose_spec.2

theorem retract : (projection C).comp C.gate = Pass.id J := by
  refine Pass.eq ?_ J.zero ?_
  · rw [Pass.comp_toHom, projection_hom, C.gate_toHom, C.retract, Pass.id_toHom]
  · rw [Pass.comp_lift, ContinuousMap.comp_apply, C.gate_zero, projection_zero]
    rfl

variable (g : Pass C.W D) {b : Hom J D}

/-- The pass on the base is fixed by the actual marked auxiliary section. -/
theorem on_base (hg : g.toHom = b.comp C.baseHom) :
    (g.comp C.gate).toHom = b := by
  rw [Pass.comp_toHom, hg, C.gate_toHom, Hom.comp_assoc, C.retract, Hom.comp_id]

/-- Agreement at the distinguished lift propagates through the whole line. -/
theorem factor (hg : g.toHom = b.comp C.baseHom) :
    g = (g.comp C.gate).comp (projection C) := by
  refine Pass.eq ?_ C.W.zero ?_
  · rw [Pass.comp_toHom, on_base C g hg, projection_hom]
    exact hg
  · simp only [Pass.comp_lift, ContinuousMap.comp_apply, projection_zero, C.gate_zero]

/-- An endpoint on any sheet uses the same base pass as the auxiliary vertex. -/
theorem mark (hg : g.toHom = b.comp C.baseHom) (v : C.W.Mark) :
    g.lift v = (g.comp C.gate).lift ((projection C).lift v) :=
  congrArg (fun p : Pass C.W D => p.lift v) (factor C g hg)

/-- Both ordered marks and the route between them are projected together.
Using a dependent reading avoids changing the endpoints of a route by hand. -/
theorem route (hg : g.toHom = b.comp C.baseHom)
    {A : Type} (read : ∀ v w : D.Mark, D.Route (D.loc v) (D.loc w) → A)
    (v w : C.W.Mark) (r : C.W.Route (C.W.loc v) (C.W.loc w)) :
    let d := g.comp C.gate
    let π := projection C
    read (g.lift v) (g.lift w) (g.sendLift v w r) =
      read (d.lift (π.lift v)) (d.lift (π.lift w))
        (d.sendLift (π.lift v) (π.lift w) (π.sendLift v w r)) := by
  intro d π
  have e := congrArg (fun p : Pass C.W D => read (p.lift v) (p.lift w) (p.sendLift v w r))
    (factor C g hg)
  rw [Pass.comp_sendLift] at e
  exact e

variable {p : ℕ} [Fact p.Prime] {I : Type} [DecidableEq I] [Fintype I]
    {X : ArithmeticSystem p D I} (h : X.Integral)

/-- Integral transport of the horizontal factor at any pair of lifts. -/
theorem projected_trZ (hg : g.toHom = b.comp C.baseHom)
    (v w : C.W.Mark) (r : C.W.Route (C.W.loc v) (C.W.loc w)) :
    (h.pull g).trZ v w r = (h.pull (g.comp C.gate)).trZ
      ((projection C).lift v) ((projection C).lift w) ((projection C).sendLift v w r) := by
  apply ArithmeticSystem.Integral.up_injective
  rw [ArithmeticSystem.Integral.up_trZ, ArithmeticSystem.Integral.up_trZ]
  exact route C g hg X.tr v w r

/-- On the auxiliary section the route is exactly the base route
sent through the restriction of the original pass. -/
theorem gate_trZ (v w : J.Mark) (r : J.Route (J.loc v) (J.loc w)) :
    (h.pull g).trZ (C.gate.lift v) (C.gate.lift w) (C.gate.sendLift v w r) =
      (h.pull (g.comp C.gate)).trZ v w r := by
  apply ArithmeticSystem.Integral.up_injective
  rw [ArithmeticSystem.Integral.up_trZ, ArithmeticSystem.Integral.up_trZ]
  simp only [ArithmeticSystem.pull_tr, Pass.comp_sendLift, Pass.comp_lift,
    ContinuousMap.comp_apply]

end SectionConjecture.LogBound.MarkedCharts.DeskProjection
