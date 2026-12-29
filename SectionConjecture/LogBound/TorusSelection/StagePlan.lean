import SectionConjecture.LogBound.TorusSelection.JointPlacement
import SectionConjecture.LogBound.TorusSelection.CompositeJoint
import SectionConjecture.LogBound.TorusSelection.ShadowPlans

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

attribute [local instance] Counterexample.Coordinates.completedAlgebra
attribute [local instance] Clarity.holds

noncomputable section

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra.IsAlgebraic ℚ k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {X : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {c₀ : Counterexample G X m y} {c : c₀.Coordinates} {o : c₀.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {l : o.Charts f.π.toProjector}
  {U : ScalarOpen l.φ.W.family} {e : Setup l}
  {K : Type} [Field K] [Algebra (MvPolynomial (Fin f.π.a) U.C.R) K] {ε : ℝ} (σ : k →+* ℂ)

variable [Tangent.Current] {K₀ : IntermediateField ℚ ℂ} {Pd : MarkedSystems.Desk K₀ → Prop}
  {d : Subtype Pd} {Nd : Ordinary.Generators d} {Bt : Ordinary.Tests Nd}
  [CharZero K] [IsFractionRing (MvPolynomial (Fin f.π.a) U.C.R) K] [Algebra K ℂ]

/-- The request of a slot of the live plans `s`. -/
abbrev slotAsk {J : Type} {Ed : Subtype Pd}
    (s : J → Ordinary.LivePlan (Ordinary.admissible d Bt.selection) Ed)
    (x : Σ j, Σ c, (Ordinary.requests.{0, 0} (s j).plan (s j).allowed c).Slot) :=
  (Ordinary.requests.{0, 0} (s x.1).plan (s x.1).allowed x.2.1).ask x.2.2

variable (σ ε) in
/-- **The plan data at one stage** `a` (section-manager #542427 and #543861, oai-miner's order of
choices): everything chosen after the stage and before `Local` and the model, as one record.
Goal 2 (`stage_plan`, `GateGoals`) produces it; goal 1 (`stage_rules`) takes it.
* the refined desk `Ed` and the live plans `s` on it;
* the common generic point `B₀` with `δ₀`, `e₁`, `hz`, and the centre `B` of the descent with
  `δ`, a point in its fibre and the unit coordinate `n` (`display_section_towers`, worker-3);
* the display towers `plans` with their shadows and sections (`HasSections`) and the
  comparison `cmp` (`display_section_towers`);
* the slot seeds: the spread `S` with the slots `occ` of the requests of `s`, the carriers, the
  desk marks `m` and their conditions (`display_section_towers`), with path boxes;
* the composites: code seeds `D₀` on the centre with displays `G₀` (`atDisplay`,
  `displays_at_centre`) and their tables `T` with the table of each composite
  (`CodeSeed.TableAt`: names, vertices, records, readings; `CodeSeed.tables`, worker-3, #5430);
* the H display at the stage: a central plan `pl` of `s jH` at the flags of degree `a.d` and
  order `a.R₀`, with its columns `cH`; the middle frames are `planFrames cH` (`middle`);
* the displays of the horizontal sources: central plans `dplan` of the `s (ds t)` with their
  columns `cols` (`Horizontal.Sources.ofColumns`, from `marked_sector_displays`).
The register calibration (`base`, `P`, `energy`, `bound`, `extra` of `PrefixChart`) needs the
reference windows on the final pullback, so it is chosen after the translated graph, in
`StagePlan.Rules` (worker-3, #560459).
What makes these the data of the shared source is `StagePlanOK`. The propositional fields
are wrapped in `PLift`, so that their projections are definitions. -/
structure StagePlan (a : StageAt e)
    (n : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim)) where
  /-- The refined desk. -/
  Ed : Subtype Pd
  /-- The index of the live plans. -/
  J : Type
  [finJ : Finite J]
  /-- The live plans at the refined desk. -/
  s : J → Ordinary.LivePlan (Ordinary.admissible d Bt.selection) Ed
  /-- The field of the common generic point. -/
  K₁ : Type
  [fieldK₁ : Field K₁]
  [algK₁ : Algebra K K₁]
  [finK₁ : FiniteDimensional K K₁]
  /-- The centre of the common generic point. -/
  B₀ : Centre U (2 * p) K (⊤ : IntermediateField K K₁)
  /-- Its desk evaluation. -/
  δ₀ : Ed.1.A →+* B₀.ring
  /-- The complex embedding of `K₁`. -/
  e₁ : K₁ →+* ℂ
  /-- It extends `σ` at the generic point. -/
  hz : PLift (∀ x : k, (e₁.comp B₀.M.genericPoint) (B₀.spreadChart (MvPolynomial.C x)) = σ x)
  /-- The field of the centre of the descent. -/
  L : IntermediateField K ℂ
  [algL : Algebra K₁ L]
  [towerL : IsScalarTower K K₁ L]
  /-- The centre of the descent. -/
  B : Centre U (2 * p) K L
  /-- Its desk evaluation. -/
  δ : Ed.1.A →+* B.ring
  /-- A point in the fibre of the centre. -/
  fibre : PLift (Nonempty B.Fibre)
  /-- The coordinate `n` minus one is a unit on the centre. -/
  unit : PLift (IsUnit ((B.chart.y n).val - 1))
  /-- The bound of the fees. -/
  M : ℕ
  /-- The display towers of the codes of `s`. -/
  plans : ∀ j, DisplayTower s B₀ δ₀ e₁ hz.down M j
  /-- The fees are bounded by `M`. -/
  fee : PLift (∀ j, (displayAssembly s j).fee ≤ M)
  /-- The towers are shadowed. -/
  shadow : PLift (∀ j, (plans j).Shadowed)
  /-- The towers keep their sections. -/
  sections : PLift (∀ j, (plans j).HasSections)
  /-- The comparison of the towers with the centre. -/
  cmp : TupleOrigin.Comparisons B₀ e₁ (fun j => (plans j).origin) B
  /-- It is the desk evaluation on the desk. -/
  hcmp : PLift (cmp.incl.comp δ₀ = δ)
  /-- The seed spread of the slots. -/
  S : SeedSpread B σ
  /-- The returns of the spread are the slots of the requests of `s`. -/
  occ : S.Λ ≃ Σ j, Σ c, (Ordinary.requests.{0, 0} (s j).plan (s j).allowed c).Slot
  /-- Each seed carries the paired system of the request of its return. -/
  carr : ∀ x, S.Carrying (S.kind x) (slotAsk s (occ x))
  /-- The desk marks of the fibre points. -/
  m : B.Fibre → (Ed.1 : Hall).Mark
  /-- The actual paths and markings of the seeds (`SeedSpread.Marked`). -/
  marked : PLift (letI : TopologicalSpace B.Fibre := ⊥
    ∃ (A : S.Actual) (mk : ∀ t j, LegendreBlock.Marking (A.P t j) (S.C₀ t).W)
      (diag : ∀ x j, SeedEstimates.GeneratingLine.Diagonal (mk (S.kind x) j)
        (slotAsk s (occ x)).Y.V (carr x).left (carr x).right),
      Function.Bijective S.kind ∧ S.Marked A (fun x => slotAsk s (occ x)) carr mk diag)
  /-- The central comparison with the requests (`SeedSpread.Central`). -/
  central : PLift (S.Central (fun x => slotAsk s (occ x)) carr δ)
  /-- The desk marks (`SeedBase.DeskMarked`). -/
  desk : PLift (S.DeskMarked (fun x => slotAsk s (occ x)) carr δ m)
  /-- The depths of the slot seeds. -/
  depth : S.Seed → ℕ
  /-- Their path boxes. -/
  boxes : ∀ t, PathBoxes (S.routes t).path (S.routes t).patches ε (depth t + 2)
  /-- The index of the composites (the display codes of `s`). -/
  Λ : Type
  [finΛ : Finite Λ]
  /-- The variation tuples of the composites. -/
  O : Λ → VariationTuple
  /-- The tensor indices of the composites. -/
  I : Λ → Type
  [fintypeI : ∀ j, Fintype (I j)]
  [decI : ∀ j, DecidableEq (I j)]
  /-- The tensors of the composites. -/
  V : ∀ j, TensorPresentation (O j) (I j)
  /-- The precisions of the displays. -/
  N₀ : Λ → ℕ
  /-- The determinants of the displays. -/
  det₀ : Λ → ℕ
  /-- The code seeds on the centre (`atDisplay plans cmp`, pinned by `StagePlanOK`). -/
  D₀ : ∀ j, CodeSeed σ B.spreadChart (V j)
  /-- Their displays (`displays_at_centre`). -/
  G₀ : ∀ j, (D₀ j).Display e (N₀ j) (det₀ j)
  /-- The tables of the composites (`CodeSeed.tables`). -/
  T : (CodeSeed.base D₀).Tables e
  /-- Each composite has its table in `T` (`CodeSeed.TableAt`, the middle of `CodeSeed.tables`):
  the same names, one vertex bijection with the records, tours and centres, and the readings. -/
  matched : PLift (∀ t, CodeSeed.TableAt G₀ T t)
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

attribute [instance] StagePlan.finJ StagePlan.fieldK₁ StagePlan.algK₁ StagePlan.finK₁
  StagePlan.algL StagePlan.towerL StagePlan.finι StagePlan.finΛ StagePlan.fintypeI
  StagePlan.decI

namespace StagePlan

variable {a : StageAt e}
  {n : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim)}
  (D : StagePlan σ ε (d := d) (Bt := Bt) (U := U) (K := K) a n)

/-- The horizontal line at the desk. -/
abbrev horizontal : Horizontal D.B := Horizontal.atDesk σ D.Ed.1 D.δ

/-- The placement at the desk, at the first point of the fibre. -/
abbrev placement : D.horizontal.Placement D.Ed.1 :=
  Horizontal.placement D.δ D.fibre.down.some (D.Ed.1.loc (D.m D.fibre.down.some))
    (D.desk.down.1 _)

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
abbrev slots : SeedInput D.B ε := D.S.input D.depth D.boxes

/-- The systems of the slots. -/
abbrev slotSystems : SeedSystems D.slots σ := D.S.systems D.depth D.boxes

/-- The joint input of the stage: slots, composites, and the desk copies of the displays and
the middle systems. -/
abbrev input : SeedInput D.B ε :=
  (D.slots.join (D.T.pinned ε)).withDesks D.horizontal (D.ι ⊕ ((D.s D.jH).plan.Node ⊕ Unit))

/-- The systems of the joint input (`Horizontal.Sources.systemsWith`). -/
abbrev systems : SeedSystems D.input σ :=
  D.sources.systemsWith D.placement D.middle (D.slotSystems.join (D.T.systems ε))

end StagePlan

end
end SectionConjecture.LogBound.TorusSelection.Coverage
