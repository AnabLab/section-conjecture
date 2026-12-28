import SectionConjecture.LogBound.PriceChange.FrameChart
import SectionConjecture.LogBound.JointPlan.Centres.Readings

/-!
# Prescribed references on both registers

Proof-ProbeGrids §§5–6 and trrank 293–360. Use the same arithmetic
kernel charts for the finite expression and the ray of the lifted
flag. Only the evaluation in an arena needs the grid input.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.JointPlan.ProbeReadings

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Grid Filter Realization MeasuredFlags Centres
open scoped Alphabet

attribute [local instance] Frame.finite Lifts.finite
  Wires.mainA Wires.mainB Wires.arcA Wires.arcB

variable {S : MarkedWires.Shape} {V : Flags.Survey} {sch : V.Schedule} {h d : ℕ}

section Steps

variable {r : ℕ → Flags.Registers} [∀ k, Alphabet (r k).A] [∀ k, Alphabet (r k).B]

/-- Use only the subgroups at this scale, with the same condition
on the two real copies. -/
def stepChart (e : Steps r) (k : ℕ) :
    FlagMetric.RayCharts (DigitWindows.PairedData.ofW ((r k).AB × (r k).AB)).X :=
  frameChart (fun j => (e.Y j k).prod (e.Y j k))
    (fun _ _ h => AddSubgroup.prod_mono (e.down h k) (e.down h k)) e.n

theorem stepChart_depth (e : Steps r) (k : ℕ) : (stepChart e k).depth = e.n :=
  frameChart_depth _ _ _

/-- Ordinary evaluation. The chart is fixed before choosing the grid. -/
abbrev stepRay (Q : GridInputs.Input sch) (t : ℕ) (e : Steps r) (i : ℕ) :
    (Q.engine i).arena (registerAt r sch.scale i).X :=
  (stepChart e (sch.scale i)).ray (Q.engine i).arena ScaleCap.l (t * ScaleCap.width)

theorem stepRay_atDepth (Q : GridInputs.Input sch) (t : ℕ) (e : Steps r) (i : ℕ) :
    AtDepth e.n t (stepRay Q t e i) :=
  ⟨stepChart e (sch.scale i), stepChart_depth .., rfl⟩

end Steps

/-- The actual five families of prescribed charts satisfy the
transfer and speed requirements on all lifts simultaneously. -/
theorem stepRays_at_speed (f : Frame S h d) (Q : GridInputs.Input sch) (width ε : ℝ) (t : ℕ) :
    let F : Bands := ⟨S.format width, S.format width⟩
    let K := f.wires sch.scale width ε
    let D := f.commonDiagram sch.scale width ε
    let rF := stepRay Q t (Steps.F D)
    let rE := stepRay Q t (Steps.E D.r)
    let rG := stepRay Q t (Steps.graph D.r)
    let rV := fun i ν => stepRay Q t (Steps.V D ν) i
    let rH := stepRay Q t (Steps.H K.a)
    MeasuredFlags.Orders D.A D.B sch.scale Q.Z.U F.exponent →
    MeasuredFlags.Orders (fun k => (K.a k).A) (fun k => (K.a k).B) sch.scale Q.Z.U
      F.exponent →
    OrdinaryRays f Q width ε t rF rE rG rV rH ∧
    RaysAt f Q width ε t rF rE rG rV rH ∧
    let C := raySpeed S width ε t
    ∀ᶠ i in (Q.Z.U : Filter ℕ),
      dist (rF i) (commonCold f Q width ε i) ≤ C * √(Real.log (Q.Z.K.height i)) ∧
      dist (rE i) (commonCold f Q width ε i) ≤ C * √(Real.log (Q.Z.K.height i)) ∧
      dist (rG i) (commonCold f Q width ε i) ≤ C * √(Real.log (Q.Z.K.height i)) ∧
      (∀ ν, dist (rV i ν) (commonCold f Q width ε i) ≤ C * √(Real.log (Q.Z.K.height i))) ∧
      dist (rH i) (arcCold f Q width ε i) ≤ C * √(Real.log (Q.Z.K.height i)) := by
  intro F K D rF rE rG rV rH hOm hOa
  have hr (e : Steps D.r) := frameChart_rays _ (both_antitone e sch.scale) e.pos Q.engine t
  have hH := frameChart_rays _ (both_antitone (Steps.H K.a) sch.scale) (Steps.H K.a).pos Q.engine t
  refine ⟨fun i => ⟨stepRay_atDepth Q t (Steps.F D) i, stepRay_atDepth Q t (Steps.E D.r) i,
      stepRay_atDepth Q t (Steps.graph D.r) i, fun ν => stepRay_atDepth Q t (Steps.V D ν) i,
      stepRay_atDepth Q t (Steps.H K.a) i⟩, ?_, ?_⟩
  · intro u v hu c U hU hl _
    filter_upwards [(hr (Steps.F D)).2 hU, (hr (Steps.E D.r)).2 hU, (hr (Steps.graph D.r)).2 hU,
      Filter.eventually_all.2 fun ν => (hr (Steps.V D ν)).2 hU, hH.2 hU] with q h₁ h₂ h₃ h₄ h₅
    exact ⟨h₁, h₂, h₃, h₄, h₅⟩
  · have hσ : 0 ≤ (t : ℝ) * ScaleCap.width := by rw [rig_width]; positivity
    dsimp only [raySpeed]
    filter_upwards [width_both_le hOm, width_both_le hOa] with i hm ha
    have hh : (Q.Z.fuel i).k = ((sch.scale i ^ 2 : ℕ) : ℝ) := Q.height i
    rw [hh]
    have hM : (0 : ℝ) ≤ F.exponent := Nat.cast_nonneg _
    have hle (n : ℕ) (hn : n ≤ D.s + 4) : (n : ℝ) ≤ (D.s + 4 : ℕ) := by exact_mod_cast hn
    have bound (e : Steps D.r) (he : e.n ≤ D.s + 4) :=
      dist_le_of_width ((hr e).1 i) (Nat.cast_nonneg _) (hle _ he) hσ hm hM
    exact ⟨bound (Steps.F D) (by simp [Steps.F]),
      bound (Steps.E D.r) (by simp [Steps.E, Steps.one]),
      bound (Steps.graph D.r) (by simp [Steps.graph, Steps.one]),
      fun ν => bound (Steps.V D ν) (by simp [Steps.V]),
      dist_le_of_width (hH.1 i) (Nat.cast_nonneg _) (hle _ (by simp [Steps.H, Steps.one]))
        hσ ha hM⟩

end
end SectionConjecture.LogBound.JointPlan.ProbeReadings
