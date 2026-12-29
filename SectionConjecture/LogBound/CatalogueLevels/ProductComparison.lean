import SectionConjecture.LogBound.JointPlan.Centres.MeasuredComparison
import SectionConjecture.LogBound.CatalogueLevels.PrescribedReadings

/-!
# Comparing products using measured samples from the retained layer

Use the physical sampling theorem with the whole sample concentrated
at one lift. In slot zero we obtain an actual grid for the display,
on the retained sheet. Evaluate both representative assertions there.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.JointPlan.Frame.LayerDistances

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid ValuedLattice Filter Topology
open Active Active.Stage Realization MeasuredFlags Centres ProbeReadings
open scoped Alphabet

attribute [local instance] Frame.finite Lifts.finite Wires.mainA Wires.mainB Wires.arcA Wires.arcB

variable {V : Flags.Survey} {sch : V.Schedule} {Q : GridInputs.Input sch} {N : ℕ}
    {vr : Grid.Rates} {G : GridInputs.Layer Q N vr} {S : MarkedWires.Shape}
    {h d R t : ℕ} {width ε : ℝ} {σ : ℕ → ℝ} {B : Scales.Band}
    {f : Frame S h d} {u v : ℕ → ℕ}
    {D : f.LayerDistances Q G width ε σ t}

private theorem nonempty_lift (f : Frame S h d) (i : ℕ) : Nonempty (f.Γ i) := by
  obtain ⟨z, _⟩ := WeightedSample.compress ((f.lifts id 0 0 0).x i)
    (f.law.nonneg i) (f.law.total i)
  exact ⟨z.index 0⟩

private def concentrated (D : f.LayerDistances Q G width ε σ t) (a : ∀ i, f.Γ i) :
    ((f.withDistances D.distance).lifts sch.scale width ε t).Sample := fun i =>
  ⟨fun _ => a i, fun k => if k = 0 then 1 else 0, fun k => by split <;> norm_num, by simp⟩

/-- A second pair of product arrays representing the same measured
products agrees with the ordinary pair uniformly on the good lifts.
Use the same sample in both comparisons. No independence of profiles
or uniqueness of bases is required. -/
theorem OnPhysical.dist_products (hp : D.OnPhysical u v B R) (H : Ranks.Hodge h d R)
    (sq : ∀ i, u i = sch.scale i ^ 2) (hu : StrictMono u) (hv : StrictMono v)
    (x : ∀ i, f.Γ i → f.CommonAt Q width ε i) (y : ∀ i, f.Γ i → f.ArcAt Q width ε i)
    (hx : CommonReps f Q G width ε σ x) (hy : ArcReps f Q G width ε σ y)
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ i in Q.Z.U.toFilter, ∀ a ∈ f.good i,
      dist (x i a) (D.common i a) ≤ δ * (ScaleCap.width * √(Real.log (Q.Z.K.height i))) ∧
      dist (y i a) (D.arc i a) ≤ δ * (ScaleCap.width * √(Real.log (Q.Z.K.height i))) := by
  let : ∀ i, Nonempty (f.Γ i) := nonempty_lift f
  obtain ⟨c, hc, h⟩ := Active.lift_vanishing
  obtain ⟨U, hU, he, hz⟩ := h hu hv Q.Z.U Q.free
  have both : ∀ z : ∀ i, f.Γ i, (∀ᶠ i in Q.Z.U.toFilter, z i ∈ f.good i) →
      ∀ᶠ q in U.toFilter, let : World := q.world
        Together (sLog (Active.value u q.i)) (Q.pointAt (fun i => x i (z i)) q.i)
          (Q.pointAt (fun i => D.common i (z i)) q.i) ∧
        Together (sLog (Active.value u q.i)) (Q.pointAt (fun i => y i (z i)) q.i)
          (Q.pointAt (fun i => D.arc i (z i)) q.i) := by
    intro z hg
    obtain ⟨p, _, _, _, gm, ga⟩ := hp c hc U hU he hz (concentrated D z)
      (hg.mono fun _ h _ => h) H
    filter_upwards [gm, ga, hx sq U hU he hz z hg, D.common_rep sq U hU he hz z hg,
      hy sq U hU he hz z hg, D.arc_rep sq U hU he hz z hg]
      with q hm ha hxq hdq hyq heq
    let : World := q.world
    constructor
    · obtain ⟨_, _, points⟩ := hm
      obtain ⟨g, r, onGrid, sheet, _⟩ := points 0
      obtain ⟨e, _⟩ := sheet.2
      exact ⟨_, e, _, _, _, hxq g r onGrid sheet e, hdq g r onGrid sheet e⟩
    · obtain ⟨_, _, points⟩ := ha
      obtain ⟨g, r, onGrid, sheet, _⟩ := points 0
      obtain ⟨e, _⟩ := sheet.2
      exact ⟨_, e, _, _, _, hyq g r onGrid sheet e, heq g r onGrid sheet e⟩
  have hk := (hu.tendsto_atTop.mono_left Q.free).eventually (eventually_gt_atTop 1)
  filter_upwards [uniform_of_together hU he Q f.good x D.common
    (fun z hg => (both z hg).mono fun _ h => h.1) hd,
    uniform_of_together hU he Q f.good y D.arc
      (fun z hg => (both z hg).mono fun _ h => h.2) hd, hk] with i hm ha hi
  intro a hgood
  have hs : 0 < Real.log (u i) := Real.log_pos (by exact_mod_cast hi)
  have hT : 0 < ScaleCap.width * √(Real.log (u i)) := by rw [rig_width]; positivity
  have e : (Q.Z.fuel i).k = (u i : ℝ) := (Q.height i).trans (by rw [sq i])
  rw [e]
  exact ⟨(div_le_iff₀ hT).mp (hm a hgood), (div_le_iff₀ hT).mp (ha a hgood)⟩

end

end SectionConjecture.LogBound.JointPlan.Frame.LayerDistances
