import SectionConjecture.LogBound.CatalogueLevels.OrdinaryChoices
import SectionConjecture.LogBound.JointPlan.Centres.FixedCharts

/-!
# The five references from the original common and arc diagrams

Trrank 293–360, trchoice 348–405. The label table takes the actual
flag of restrictions on the doubled register. Evaluating this table
on the selected scales preserves the original products and gives the
five transferred readings, all under the same speed bound.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.JointPlan
noncomputable section

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid ValuedLattice
open scoped Alphabet
open Filter Topology
open Active Active.Stage Realization MeasuredFlags Centres

attribute [local instance] Frame.finite Wires.mainA Wires.mainB Wires.arcA Wires.arcB

variable {S : MarkedWires.Shape} {V : Flags.Survey} {sch : V.Schedule} {h d t : ℕ}
  {N : ℕ} {vr : Grid.Rates} {width ε : ℝ}

namespace ProbeReadings.FixedCharts

variable {r : ℕ → Flags.Registers} [∀ k, Alphabet (r k).A] [∀ k, Alphabet (r k).B]

/-- Restrict a diagram at the label `k`, prior to any choice of
subsequence or engine. -/
def atLabel (a : Steps r) (k : ℕ) : FlagMetric.RayCharts (registerAt r id k).X :=
  charts (fun j => Register.both id (a.Y j) k) (fun _ _ h => both_antitone a id h k) a.n

/-- The chart depth is the number of steps including the final inclusion. -/
theorem atLabel_depth (a : Steps r) (k : ℕ) : (atLabel a k).depth = a.n :=
  depth _ _ a.pos

/-- Heat this same chart table at any time and on any given schedule. -/
def point (a : Steps r) (Q : GridInputs.Input sch) (t i : ℕ) :
    (Q.engine i).arena (registerAt r sch.scale i).X :=
  (atLabel a (sch.scale i)).ray (Q.engine i).arena ScaleCap.l (t * ScaleCap.width)

theorem atDepth (a : Steps r) (Q : GridInputs.Input sch) (t i : ℕ) :
    AtDepth a.n t (point a Q t i) :=
  ⟨atLabel a (sch.scale i), atLabel_depth _ _, rfl⟩

variable (f : Frame S h d) (Q : GridInputs.Input sch) (width ε : ℝ) (t : ℕ)

local notation "D" => f.commonDiagram sch.scale width ε
local notation "K" => f.wires sch.scale width ε

/-- Each reference uses the steps of its own flag and the same
original label, including the request-dependent V register. -/
theorem transferred :
    RaysAt f Q width ε t (point (Steps.F D) Q t) (point (Steps.E (D).r) Q t)
      (point (Steps.graph (D).r) Q t) (fun i ν => point (Steps.V D ν) Q t i)
      (point (Steps.H (K).a) Q t) := by
  intro u v hu c U hU hl _
  have hr (a : Steps (D).r) := (read _ (both_antitone a sch.scale) a.pos Q.engine t).2
    (U := U) hU
  have ha := (read _ (both_antitone (Steps.H (K).a) sch.scale) (Steps.H (K).a).pos
    Q.engine t).2 (U := U) hU
  filter_upwards [hr (Steps.F D), hr (Steps.E (D).r), hr (Steps.graph (D).r),
    Filter.eventually_all.2 fun ν : Request h d => hr (Steps.V D ν), ha] with q h₁ h₂ h₃ h₄ h₅
  exact ⟨h₁, h₂, h₃, h₄, h₅⟩

end ProbeReadings.FixedCharts

open ProbeReadings ProbeReadings.FixedCharts
namespace Frame.LayerDistances

variable {f : Frame S h d} {Q : GridInputs.Input sch} {G : GridInputs.Layer Q N vr}
    {σ : ℕ → ℝ} (L : f.LayerDistances Q G width ε σ t)

local notation "D" => f.commonDiagram sch.scale width ε
local notation "K" => f.wires sch.scale width ε

/-- Install the original chart table before computing any distances.
Only the references are set here. Both products are those supplied
on the full fibre. -/
def fromLabels : f.LayerDistances Q G width ε σ t :=
  { L with
    rayF := point (Steps.F D) Q t
    rayE := point (Steps.E (D).r) Q t
    rayGraph := point (Steps.graph (D).r) Q t
    rayV := fun i ν => point (Steps.V D ν) Q t i
    rayH := point (Steps.H (K).a) Q t
    rays := transferred f Q width ε t }

/-- The readings used in the comparison have their five prescribed depths. -/
theorem fromLabels_ordinary :
    OrdinaryRays f Q width ε t L.fromLabels.rayF L.fromLabels.rayE
      L.fromLabels.rayGraph L.fromLabels.rayV L.fromLabels.rayH :=
  fun i => ⟨atDepth (Steps.F D) Q t i, atDepth (Steps.E (D).r) Q t i,
    atDepth (Steps.graph (D).r) Q t i, fun ν => atDepth (Steps.V D ν) Q t i,
    atDepth (Steps.H (K).a) Q t i⟩

/-- The cap on the actual marked products survives at every lift. -/
theorem fromLabels_products (h : L.AllProductCaps) : L.fromLabels.AllProductCaps := h

set_option maxHeartbeats 400000 in
/-- The uniform speed bound for the same fixed chart table. -/
theorem fromLabels_speed (he : 0 < ε) {u : ℕ → ℕ} (hu : ∀ i, u i = sch.scale i ^ 2)
    (hf : (f.wires sch.scale width ε).Fits u Q.Z.U) :
    L.fromLabels.RayBounds (raySpeed S width ε t) := by
  have hw := sch.strictMono.tendsto_atTop.mono_left Q.free
  obtain ⟨_, _, hOm, hOa, _⟩ := (f.wires sch.scale width ε).bounds he hf hu hw
  have hr (a : Steps (D).r) := (read _ (both_antitone a sch.scale) a.pos Q.engine t).1
  let F : Bands := ⟨S.format width, S.format width⟩
  have hF := hr (Steps.F D)
  have hE := hr (Steps.E (D).r)
  have hG := hr (Steps.graph (D).r)
  have hV (ν : Request h d) := hr (Steps.V D ν)
  have hH := (read _ (both_antitone (Steps.H (K).a) sch.scale) (Steps.H (K).a).pos Q.engine t).1
  have hσ : 0 ≤ (t : ℝ) * ScaleCap.width :=
    mul_nonneg (Nat.cast_nonneg t) (by rw [rig_width]; norm_num)
  unfold RayBounds
  dsimp only [raySpeed]
  filter_upwards [width_both_le hOm, width_both_le hOa] with i hm ha
  have hh : (Q.Z.fuel i).k = ((sch.scale i ^ 2 : ℕ) : ℝ) := Q.height i
  rw [hh]
  have hM : (0 : ℝ) ≤ F.exponent := Nat.cast_nonneg _
  have hle (n : ℕ) (hn : n ≤ (D).s + 4) : (n : ℝ) ≤ ((D).s + 4 : ℕ) := by exact_mod_cast hn
  refine ⟨dist_le_of_width (hF i) (Nat.cast_nonneg _) (hle _ (by simp [Steps.F])) hσ hm hM,
    dist_le_of_width (hE i) (Nat.cast_nonneg _) (hle _ (by simp [Steps.E, Steps.one])) hσ hm hM,
    dist_le_of_width (hG i) (Nat.cast_nonneg _)
      (hle _ (by simp [Steps.graph, Steps.one])) hσ hm hM,
    fun ν => dist_le_of_width (hV ν i) (Nat.cast_nonneg _) (hle _ (by simp [Steps.V])) hσ hm hM,
    dist_le_of_width (hH i) (Nat.cast_nonneg _)
      (hle _ (by simp [Steps.H, Steps.one])) hσ ha hM⟩

end Frame.LayerDistances
end
end SectionConjecture.LogBound.JointPlan
