import SectionConjecture.LogBound.TorusSelection.PlanArrows
import SectionConjecture.LogBound.TraceCharts.HotBridge
import SectionConjecture.LogBound.SeedEstimates.PlanFuels

/-!
# The H diagram of a live plan, computed from the plan

(P1) of the H certificate (#2120, trmark 188–220; section-manager #542722). The `HDiagram` of a
live plan as a definition, not an existence statement:

* `Arr := s.plan.Edge ⊕ Unit`: the arrows of the plan (the cleared arrows and the block
  injections and projections of the sums) and the last arrow into the output, with their central
  arrows `planArrow` (#5332);
* `Hot := s.plan.tree.Code`: one hot block at each fuel occurrence of the plan, the index of
  `Plan.openingAt` and of the clause `openings` of `ticketGraph_eq`. Its incidence is that of the
  hot-to-seed central arrow (`SeedLines.hotArrow`, #5426; `HotOpening.slot` of #5504 is its
  incidence) from the vertex of the plan at the occurrence (`Plan.fuelNode`): there
  `Plan.changesOf` takes the hot change of the opening to be the change at that vertex. The
  arrows are built from the reference ticket `u₀`, chosen before the diagram (worker-1);
* `Single := Aux ⊕ Roots`: the auxiliary columns at ordinary vertices
  (`SpreadIncidence.ofTipColumn`) and the cusp roots (`SpreadIncidence.ofCuspRoot`), each with
  its vertex. The plan has no index for these yet: they are given as finite families.

Coverage, by construction (`planDiagram_arrow`, `planDiagram_hot`, `planDiagram_single`): every
arrow of the plan, the last arrow and every fuel occurrence has an index. The instruction of the
diagram (`HDiagram.normalizes`) normalizes every arrow of the plan (`planNormal_of_normalizes`,
the premise `PlanNormal` of (S1)) and every hot block (`hot_normal_of_normalizes`).

The results are `def`s rather than `theorem`s, as in `PlanArrows`: writing the `.olean` scans the
type of every public theorem, and this context is long.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors AlgebraicGeometry

noncomputable section

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {σ : k →+* ℂ} {O : OriginChart G}
  {s : V.family.Normalized O} {ι : Type} {z : ι → O.R}

namespace SeedLines

variable {S : Type} {J I H : S → Type} {D : ∀ t, B.Paths (J t) (I t) (H t)}
  {C : (Centre.Paths.jointPaths D).OnCover s z σ} (a : SeedLines C)
  (F : ∀ t, SeedFrames (a.line t).cage.W)
  [Fintype S] (levels : S → ℕ)
  (e₀ : ℕ+) (he₀ : ∀ i, Nat.card (GL (F i).I (ZMod (2 ^ levels i))) ∣ e₀.val)
  [DecidableEq S] [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
  [Nontrivial (C.P.Cover B.ring)]

/-- **An auxiliary column at an ordinary vertex** `v`: a point of the actual desk of `v` with
itself over a mark of its line, and a vector `w` that the tip monodromy of every desk loop fixes
(the data of `SpreadIncidence.ofTipColumn`). -/
structure TipColumn (v : Σ t, J t) where
  /-- The vertex is off the holes. -/
  hc : (a.line v.1).M.centre v.2 ∉ (a.line v.1).M.line.holes
  /-- The point of the desk base. -/
  u : (a.actualDesk F levels e₀ he₀ v v).R₀ →+* ℂ
  /-- The mark below it. -/
  s₀ : (a.line v.1).cage.W.Mark
  hs₀ : u.comp ((a.actualDesk F levels e₀ he₀ v v).tipBase hc) =
    ((a.line v.1).cage.W.loc s₀).toRingHom
  /-- The fixed vector. -/
  w : (F v.1).I → ZMod (2 ^ levels v.1)
  hw : ∀ γ, ((a.actualDesk F levels e₀ he₀ v v).tipMonodromy hc hs₀ γ).val *ᵥ w = w

variable {a F levels e₀ he₀}

/-- The incidence of an auxiliary column, with its equivariance. -/
def TipColumn.slot {v : Σ t, J t} (T : a.TipColumn F levels e₀ he₀ v) :
    {i : SpreadIncidence (AtSpread.jointSpread a F levels e₀ he₀) //
      i.Equivariant (AtSpread.decks a F levels e₀ he₀)} :=
  ⟨SpreadIncidence.ofTipColumn a F levels e₀ he₀ v T.hc T.hs₀ T.w T.hw,
    SpreadIncidence.ofTipColumn_equivariant v T.hc T.hs₀ T.w T.hw⟩

variable (a F levels e₀ he₀) in
/-- The incidence of a cusp root at `v`, with its equivariance. -/
def cuspRootSlot (v : Σ t, J t) (base : (EtSite (Sp (a.actualDesk F levels e₀ he₀ v v).R₀)).pt) :
    {i : SpreadIncidence (AtSpread.jointSpread a F levels e₀ he₀) //
      i.Equivariant (AtSpread.decks a F levels e₀ he₀)} :=
  ⟨SpreadIncidence.ofCuspRoot a F levels e₀ he₀ v base,
    SpreadIncidence.ofCuspRoot_equivariant v base⟩

end SeedLines
end
end SectionConjecture.LogBound.TraceCharts

namespace SectionConjecture.LogBound.TorusSelection.Coverage

open SAV AV Vertical TorusCharts TorusCharts.Centre
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open TorusLevels OAI.NumberTheory.Transcendence.Groups JointPlan.Centres
open TraceCharts MarkedCharts TorusExpansion
open scoped Polynomial

attribute [local instance] Counterexample.Coordinates.completedAlgebra

noncomputable section

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra.IsAlgebraic ℚ k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {X : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {c₀ : Counterexample G X m y} {c : c₀.Coordinates} {o : c₀.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {l : o.Charts f.π.toProjector}
  {U : ScalarOpen l.φ.W.family} {e : Setup l}
  {N : ℕ} {K L' : Type} [Field K] [Field L']
  [Algebra (MvPolynomial (Fin f.π.a) U.C.R) K] [Algebra K L']
  {B : Centre U N K L'} {ε : ℝ}

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open FormalFlags Transport Matrix AlgebraicGeometry EtalePathAction
open SeedEstimates.CircleSeed.GeometricTree SeedEstimates.CircleSeed.GeometricTree.Ordinary
open LevelTorsors
open scoped Grid

attribute [local instance] Clarity.holds

namespace Horizontal.Sources


variable [Tangent.Current] {K₀ : IntermediateField ℚ ℂ} {P : MarkedSystems.Desk K₀ → Prop}
  {d₀ D : Subtype P} {Ng : Generators d₀} {Ts : Tests Ng}
  {s : LivePlan (admissible d₀ Ts.selection) D} {h d R₀ : ℕ}
  {Fl : ModuleFlag K₀ (PeriodFlags.Ix h d R₀)} {Yp : Panel 2 D.1 (PeriodFlags.Ix h d R₀)}
  {pl : CentralPlan (admissible d₀ Ts.selection) D Yp Fl s} {a : DisplayColumns pl}
  {ι : Type} [Finite ι] {A : Sources (admissible d₀ Ts.selection) D ι} {H : Horizontal B}
  {E : H.Placement D.1} {S : SeedInput B ε} {Y : SeedSystems S H.emb}
  {r : (S.withDesks H (ι ⊕ (s.plan.Node ⊕ Unit))).joint.OnCover l.sectionAtZero
    (fun g : e.Y => g.val) H.emb}
  {R : (A.systemsWith E (planFrames a) Y).Realization r}
  [Fintype (S.withDesks H (ι ⊕ (s.plan.Node ⊕ Unit))).Seed]
  [DecidableEq (S.withDesks H (ι ⊕ (s.plan.Node ⊕ Unit))).Seed]
  [∀ i, Fintype (Routes.Vertex ((S.withDesks H (ι ⊕ (s.plan.Node ⊕ Unit))).E i)
    ((S.withDesks H (ι ⊕ (s.plan.Node ⊕ Unit))).A i)
    ((S.withDesks H (ι ⊕ (s.plan.Node ⊕ Unit))).depth i))]
  [∀ i, DecidableEq (Routes.Vertex ((S.withDesks H (ι ⊕ (s.plan.Node ⊕ Unit))).E i)
    ((S.withDesks H (ι ⊕ (s.plan.Node ⊕ Unit))).A i)
    ((S.withDesks H (ι ⊕ (s.plan.Node ⊕ Unit))).depth i))]
  [Nontrivial (r.P.Cover B.ring)]
  {levels : (S.withDesks H (ι ⊕ (s.plan.Node ⊕ Unit))).Seed → ℕ} {e₀ : ℕ+}
  {he₀ : ∀ i, Nat.card (GL (R.frames i).I (ZMod (2 ^ levels i))) ∣ e₀.val}
  {L₀ : Region}
  (V : R.lines.VertexSeats levels (planSlot (s := s) (S := S) (H := H) (ι := ι)) L₀.len)
  (σ : ∀ α : s.plan.Edge ⊕ Unit, R.lines.DeskSeat R.frames levels e₀ he₀
    (v₁ := V.vertex (arrSrc α)) (v₂ := V.vertex (arrTgt α)) (V.hc (arrSrc α)) (V.hc (arrTgt α)))
  (hot : ∀ c : s.plan.tree.Code,
    Σ v₂, R.lines.CentralArrow R.frames levels e₀ he₀ (V.vertex (.inl (s.plan.fuelNode c))) v₂)
  {Aux : Type} [Fintype Aux] (aux : Aux → Σ v, R.lines.TipColumn R.frames levels e₀ he₀ v)
  {Roots : Type} [Fintype Roots]
  (roots : Roots → Σ v, (EtSite (Sp (R.lines.actualDesk R.frames levels e₀ he₀ v v).R₀)).pt)

/-- **The H diagram of a live plan**, computed from the plan: the arrows of the plan and the
last arrow (`planArrow`), the hot block of every fuel occurrence (`SeedLines.hotArrow`), the
auxiliary columns and the cusp roots. -/
def planDiagram : R.lines.HDiagram R.frames levels e₀ he₀ where
  Arr := s.plan.Edge ⊕ Unit
  src α := V.vertex (arrSrc α)
  tgt α := V.vertex (arrTgt α)
  arrow := planArrow V σ
  Hot := s.plan.tree.Code
  hot c := SpreadIncidence.ofCentralArrow R.lines R.frames levels e₀ he₀ (hot c).2
  hot_equivariant c := SpreadIncidence.ofCentralArrow_equivariant (hot c).2
  Single := Aux ⊕ Roots
  single := Sum.elim (fun x => ((aux x).2.slot).1)
    (fun x => (SeedLines.cuspRootSlot R.lines R.frames levels e₀ he₀ (roots x).1 (roots x).2).1)
  single_equivariant
    | .inl x => ((aux x).2.slot).2
    | .inr x => (SeedLines.cuspRootSlot R.lines R.frames levels e₀ he₀ (roots x).1 (roots x).2).2

set_option linter.defProp false in
set_option linter.unusedSectionVars false in
/-- **Coverage of the arrows.** Every arrow of the plan and the last arrow into the output is an
index of the diagram, read by its incidence `planInc` at the precision `L₀.len` at both ends. -/
def planDiagram_arrow (α : s.plan.Edge ⊕ Unit) :
    ((planDiagram V σ hot aux roots).inc (.inl α)).inc = planInc V σ α :=
  rfl

set_option linter.defProp false in
set_option linter.unusedSectionVars false in
/-- **Coverage of the hot blocks.** Every fuel occurrence `c` is an index of the diagram, read by
the hot vertex from the vertex of the plan at `c` at the precision `L₀.len`. -/
def planDiagram_hot (c : s.plan.tree.Code) :
    (planDiagram V σ hot aux roots).inc (.inr (.inl c)) =
      SpreadIncidence.ofCentralArrow R.lines R.frames levels e₀ he₀ (hot c).2 :=
  rfl

set_option linter.defProp false in
set_option linter.unusedSectionVars false in
/-- **The instruction normalizes the arrows of the plan.** An instruction that normalizes the
diagram of the plan at the readings of `u₀` gives, at every ticket `u`, changes with
`PlanNormal` (the premise of (S1), `planTicketAt_inside`, `planTicketAt_last`). -/
def planNormal_of_normalizes (δ : R.lines.TicketInstruction R.frames levels e₀ he₀)
    (u₀ : SeedLines.AtOrder.joint R.lines R.frames levels e₀ he₀ →+* qbar)
    (hδ : δ.Normalizes (planDiagram V σ hot aux roots).diagram
      fun α => ((planDiagram V σ hot aux roots).inc α).inc.read u₀)
    (u : SeedLines.AtOrder.joint R.lines R.frames levels e₀ he₀ →+* qbar) :
    PlanNormal V σ (δ.shift.raw u) u u₀ :=
  fun α => hδ u (.inl α)

set_option linter.defProp false in
set_option linter.unusedSectionVars false in
/-- **The instruction normalizes the hot blocks.** The same instruction puts the reading of the
hot block of every fuel occurrence at `u` to its reading at `u₀`. -/
def hot_normal_of_normalizes (δ : R.lines.TicketInstruction R.frames levels e₀ he₀)
    (u₀ : SeedLines.AtOrder.joint R.lines R.frames levels e₀ he₀ →+* qbar)
    (hδ : δ.Normalizes (planDiagram V σ hot aux roots).diagram
      fun α => ((planDiagram V σ hot aux roots).inc α).inc.read u₀)
    (u : SeedLines.AtOrder.joint R.lines R.frames levels e₀ he₀ →+* qbar)
    (c : s.plan.tree.Code) :
    (SeedLines.ReadIncidence.ofCentralArrow R.lines R.frames levels e₀ he₀ (hot c).2).act
        (δ.shift.raw u)
        ((SeedLines.ReadIncidence.ofCentralArrow R.lines R.frames levels e₀ he₀ (hot c).2).read u) =
      (SeedLines.ReadIncidence.ofCentralArrow R.lines R.frames levels e₀ he₀ (hot c).2).read u₀ :=
  hδ u (.inr (.inl c))

end Horizontal.Sources
end
end SectionConjecture.LogBound.TorusSelection.Coverage
