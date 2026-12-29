import SectionConjecture.LogBound.SeedEstimates.ColdDesk
import SectionConjecture.LogBound.SeedEstimates.DetectorDesk
import SectionConjecture.LogBound.SeedEstimates.NodeVertices
import SectionConjecture.LogBound.TorusSelection.StageTables

/-!
# The plan data at one stage of `gate_lists`

Part of #2120 (the finish line, #5329). `StagePlan σ ε a n` records everything chosen after the
stage `a` and before `Local` and the model (section-manager #542427, #543861): the refined desk
and its live plans, the centres, the display towers with sections, the slot seeds, the
composites with their tables, the H display at the degree and order of `a`, and the displays of
the horizontal sources. From these come the joint input `StagePlan.input`, its systems
`StagePlan.systems` and the desk placement, to which worker-3's `with_tables` applies.
`GateGoals` states the two goals on these data.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusSelection.Coverage

open SAV AV Vertical TorusCharts TorusCharts.Centre
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open TorusLevels OAI.NumberTheory.Transcendence.Groups JointPlan.Centres
open TraceCharts MarkedCharts TorusExpansion
open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open FormalFlags Transport Matrix AlgebraicGeometry EtalePathAction
open SeedEstimates.CircleSeed.GeometricTree SeedEstimates.CircleSeed.GeometricTree.Ordinary
open SeedEstimates.GeneratingLine

attribute [local instance] Counterexample.Coordinates.completedAlgebra
attribute [local instance] Clarity.holds

noncomputable section

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra.IsAlgebraic ℚ k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {X : Set G.sch.left} {mₐ : ℕ} {y : G.Point (PadicAlgCl p)}
  {c₀ : Counterexample G X mₐ y} {c : c₀.Coordinates} {o : c₀.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {l : o.Charts f.π.toProjector}
  {U : ScalarOpen l.φ.W.family} {e : Setup l}
  {K : Type} [Field K] [Algebra (MvPolynomial (Fin f.π.a) U.C.R) K] (σ : k →+* ℂ) {ε : ℝ}

variable [Tangent.Current] {K₀ : IntermediateField ℚ ℂ} {Pd : MarkedSystems.Desk K₀ → Prop}
  {d : Subtype Pd} {Nd : Ordinary.Generators d} {Bt : Ordinary.Tests Nd}
  [CharZero K] [IsFractionRing (MvPolynomial (Fin f.π.a) U.C.R) K] [Algebra K ℂ]

namespace StageSlots

variable {σ} {Ed : Subtype Pd} {J : Type} [Finite J]
    {s : J → Ordinary.LivePlan (Ordinary.admissible d Bt.selection) Ed}
    {L' : IntermediateField K ℂ} {B : Centre U (2 * p) K L'} {δ : Ed.1.A →+* B.ring}
    (u : StageSlots s σ ε B δ)

/-- Place the horizontal line at a lift which uses this slot family. -/
abbrev atLift (x : B.Fibre) : (Horizontal.atDesk σ Ed.1 δ).Placement Ed.1 :=
  Horizontal.placement (B := B) (σ := σ) (J := Ed.1) δ x (Ed.1.loc (u.m x)) (u.desk.down.1 x)

/-- The seed input from the paths on this spread. -/
abbrev input : SeedInput B ε := u.S.input u.depth u.boxes

/-- The slot systems on their prescribed input. -/
abbrev systems : SeedSystems u.input σ := u.S.systems u.depth u.boxes

variable {S₀ : SeedBase B σ} (T : S₀.Tables e)

/-- Assemble the two finite families and all desk copies on the same centre. -/
abbrev withTables (κ : Type) [Finite κ] : SeedInput B ε :=
  (u.input.join (T.pinned ε)).withDesks (Horizontal.atDesk σ Ed.1 δ) κ

/-- Read both families at that same placement. -/
abbrev withSystems (x : B.Fibre) {ι μ : Type} [Finite ι] [Finite μ]
    (A : Horizontal.Sources (Ordinary.admissible d Bt.selection) Ed ι)
    (Fm : μ → SeedFrames Ed.1) : SeedSystems (u.withTables T (ι ⊕ μ)) σ :=
  A.systemsWith (u.atLift x) Fm (u.systems.join (T.systems ε))

end StageSlots

set_option maxHeartbeats 400000 in
set_option genInjectivity false in
set_option genSizeOfSpec false in
variable (ε) in
/-- Trmark 95–119, 153–220 and 299–318. Choose the live plans at the
given stage and retain the original joint descent of all their slot
and composite towers. The H vertex and each horizontal display refer
to that same family. The reference windows for the register are
chosen later on the translated graph. -/
structure StagePlan (a : StageAt e)
    (n : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim)) where
  /-- The refined desk. -/
  Ed : Subtype Pd
  /-- The index of the live plans. -/
  J : Type
  [finJ : Finite J]
  /-- The live plans at the refined desk. -/
  s : J → Ordinary.LivePlan (Ordinary.admissible d Bt.selection) Ed
  /-- Desk tests retained by the centre, including the requested unit. -/
  ts : Finset Ed.1.A
  /-- The displayed towers, slot systems and composite tables on the same descent. -/
  table : StageTables (e := e) (U := U) (K := K) s σ ε n ts
  /-- The live plan of the H diagram. -/
  jH : J
  /-- The height of the H display. -/
  h : ℕ
  /-- The flag of the H display, at the degree and order of the stage. -/
  Fl : ModuleFlag K₀ (PeriodFlags.Ix h a.d a.R₀)
  /-- Its panel. -/
  Yp : Panel 2 Ed.1 (PeriodFlags.Ix h a.d a.R₀)
  /-- The central plan of the H display. -/
  pl : Ordinary.CentralPlan (Ordinary.admissible d Bt.selection) Ed Yp Fl (s jH)
  /-- Its columns. -/
  cH : Ordinary.DisplayColumns pl
  /-- The index of the displays of the horizontal sources. -/
  ι : Type
  [finι : Finite ι]
  /-- Their heights. -/
  dh : ι → ℕ
  /-- Their degrees. -/
  dd : ι → ℕ
  /-- Their orders. -/
  dr : ι → ℕ
  /-- Their live plans. -/
  ds : ι → J
  /-- Their panels. -/
  dZ : ∀ t, Panel 2 Ed.1 (PeriodFlags.Ix (dh t) (dd t) (dr t))
  /-- Their flags. -/
  dF : ∀ t, ModuleFlag K₀ (PeriodFlags.Ix (dh t) (dd t) (dr t))
  /-- Their central plans. -/
  dplan : ∀ t, Ordinary.CentralPlan (Ordinary.admissible d Bt.selection) Ed (dZ t) (dF t) (s (ds t))
  /-- Their columns. -/
  cols : ∀ t, Ordinary.DisplayColumns (dplan t)

attribute [instance] StagePlan.finJ StagePlan.finι

namespace StagePlan

variable {σ} {a : StageAt e}
  {n : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim)}
  (D : StagePlan σ ε (d := d) (Bt := Bt) (U := U) (K := K) a n)


/-- Centre of the joint descent. -/
abbrev B := D.table.towers.centres.B

/-- Evaluation of the refined desk on that centre. -/
abbrev δ := D.table.towers.centres.δ

/-- A point exists in the chosen fibre. -/
abbrev fibre := D.table.towers.centres.fibre

/-- The selected coordinate minus one is invertible. -/
abbrev unit := D.table.towers.centres.unit

/-- Slot systems on the joint centre. -/
abbrev S := D.table.slots.S

/-- Desk marks on the original fibre. -/
abbrev m := D.table.slots.m

/-- Depth of each slot seed. -/
abbrev depth := D.table.slots.depth

/-- Path boxes at the selected depths. -/
abbrev boxes := D.table.slots.boxes

/-- Reading of the slots at those desk marks. -/
abbrev desk := D.table.slots.desk

/-- Composite tables of the very same descent. -/
abbrev T := D.table.T

/-- The horizontal line at the desk. -/
abbrev horizontal : Horizontal D.B := Horizontal.atDesk σ D.Ed.1 D.δ

/-- The placement at the desk, at the first point of the fibre. -/
abbrev placement := D.table.slots.atLift D.table.towers.centres.fibre.down.some

/-- The horizontal sources of the displays. -/
abbrev sources : Horizontal.Sources (Ordinary.admissible d Bt.selection) D.Ed D.ι :=
  Horizontal.Sources.ofColumns D.cols

/-- The middle frames of the H diagram (`planFrames` of the H display, #5332): one integral
vertex at each vertex of the plan, then the output. -/
abbrev middle : (D.s D.jH).plan.Node ⊕ Unit → SeedFrames D.Ed.1 :=
  Sum.elim (fun x => ((D.s D.jH).plan.nodeVertex
    (fun t ht => Ordinary.onDesk_of_admissible ((D.s D.jH).allowed t ht)) x).frames)
    (fun _ => D.cH.outputVertex.frames)

/-- The slot input. -/
abbrev slots := D.table.slots.input

/-- The systems of the slots. -/
abbrev slotSystems := D.table.slots.systems

/-- The joint input of the stage: slots, composites, and the desk copies of the displays and
the middle systems. -/
abbrev input :=
  D.table.slots.withTables D.table.T (D.ι ⊕ ((D.s D.jH).plan.Node ⊕ Unit))

/-- The systems of the joint input (`Horizontal.Sources.systemsWith`). -/
abbrev systems :=
  D.table.slots.withSystems D.table.T D.table.towers.centres.fibre.down.some D.sources D.middle

end StagePlan

end
end SectionConjecture.LogBound.TorusSelection.Coverage
