import SectionConjecture.LogBound.TorusSelection.PlanDiagram
import SectionConjecture.LogBound.TraceCharts.RegisteredReference

/-!
# The registered frames of a live plan

Part of #2120 (H certificate; the H input of `calibrated_rules`, section-manager #569579). A
reference `RegisteredFrames` fixes one point `origin` of the original fibre, one point of the room
of every vertex, and the value of every incidence of its diagram at those points (`at_mark`).
Here:

* `SeedLines.ReadsAtMark`: one incidence reads a given value at the mark, at every tuple of the
  joint spread with the given room points;
* `SeedLines.RegisteredFrames.ofKinds`: the registered frames of any H diagram, from its readings
  at the mark kind by kind (arrows, hot blocks, single-frame data);
* `planMatrix`: the registered matrices of a live plan, its integral edges and the cleared last
  arrow at the precision `L₀.len`;
* `planRegistered`: the registered frames of a live plan on `planDiagram` (#5531), with
  `planMatrix`. The readings at the mark are named inputs, one per kind: the arrows of the plan
  (worker-1's plan registration, `arrowOfHall_at_mark`), the hot blocks (the restored openings of
  #5504) and the single-frame data (the tables of #5391).
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors AlgebraicGeometry
open OAI.NumberTheory.Transcendence.OverPoint EtalePathAction

noncomputable section

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {σ : k →+* ℂ} {O : OriginChart G}
  {s : V.family.Normalized O} {ι : Type} {z : ι → O.R}

namespace SeedLines

variable {S : Type} {J I H : S → Type} {D : ∀ t, B.Paths (J t) (I t) (H t)}
  {C : (Centre.Paths.jointPaths D).OnCover s z σ} {a : SeedLines C}
  {F : ∀ t, SeedFrames (a.line t).cage.W}
  [Fintype S] {levels : S → ℕ}
  {e₀ : ℕ+} {he₀ : ∀ i, Nat.card (GL (F i).I (ZMod (2 ^ levels i))) ∣ e₀.val}
  [DecidableEq S] [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
  [Nontrivial (C.P.Cover B.ring)]

variable (a F levels e₀ he₀) in
/-- **One incidence reads the value `x` at the mark** given by the point `origin` of the original
fibre and the room points `vertex`: at every tuple `t` of the joint spread over `origin` with these
room points, some point `y` of the fibre of the incidence over `t`, joined to the point of `t` by
an étale path, has the coordinate `x` (the clause of `RegisteredFrames.at_mark`). -/
def ReadsAtMark (origin : Sol C.P.zeroPoint (C.P.Cover B.ring))
    (vertex : ∀ v, Sol ((markAtFibre a F levels origin).comp
      ((AtSpread.jointSpread a F levels e₀ he₀).centre v))
      (AtOrder.room a F levels e₀ he₀ v).E)
    (α : SpreadIncidence (AtSpread.jointSpread a F levels e₀ he₀)) (x : α.inc.Value) : Prop :=
  ∀ t : Sol (markAtFibre a F levels origin) (AtSpread.T a F levels e₀ he₀),
    (∀ v, t.toRingHom.comp ((AtSpread.jointSpread a F levels e₀ he₀).frame v) =
      (vertex v).toRingHom) →
    ∃ y : Sol α.inc.base.rv α.inc.P,
      (∃ g : EtPath α.inc.base
          (ofRing ((t.toRingHom.comp α.θ).comp (algebraMap α.inc.R₀ α.inc.P))),
        g.trSol y = RoomPoints.point (t.toRingHom.comp α.θ)) ∧
      α.inc.coord y = x

/-- **The registered frames of an H diagram from its readings at the mark, kind by kind.** The
diagram `Dg` with the registered matrices `M`, the point `origin`, the embedding, the room points
`vertex` and the values `hot`, `single` of its hot blocks and single-frame data is a reference as
soon as every central arrow reads its matrix, every hot block and every single-frame incidence
its value at the mark. -/
def RegisteredFrames.ofKinds (Dg : a.HDiagram F levels e₀ he₀) (M : Dg.Matrices)
    (origin : Sol C.P.zeroPoint (C.P.Cover B.ring)) (embedding : k →+* qbar)
    (vertex : ∀ v, Sol ((markAtFibre a F levels origin).comp
      ((AtSpread.jointSpread a F levels e₀ he₀).centre v))
      (AtOrder.room a F levels e₀ he₀ v).E)
    (hot : ∀ h, (Dg.hot h).inc.Value) (single : ∀ c, (Dg.single c).inc.Value)
    (arrows : ∀ f, ReadsAtMark a F levels e₀ he₀ origin vertex
      (SpreadIncidence.ofCentralArrow a F levels e₀ he₀ (Dg.arrow f)) (M f))
    (hots : ∀ h, ReadsAtMark a F levels e₀ he₀ origin vertex (Dg.hot h) (hot h))
    (singles : ∀ c, ReadsAtMark a F levels e₀ he₀ origin vertex (Dg.single c) (single c)) :
    a.RegisteredFrames F levels e₀ he₀ where
  code := Dg
  matrix := M
  origin := origin
  embedding := embedding
  vertex := vertex
  hot := hot
  single := single
  at_mark t ht
    | .inl f => arrows f t ht
    | .inr (.inl h) => hots h t ht
    | .inr (.inr c) => singles c t ht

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

/-- **The registered matrices of a live plan** at the precision `L₀.len`: the integral matrix of
every edge of the plan, and the cleared matrix of the last arrow into the output. These are the
values that `planTicketAt_inside` and `planTicketAt_last` (#5332) read. -/
def planMatrix : (planDiagram V σ hot aux roots).Matrices
  | .inl e => DigitWindows.dropZ L₀ (s.plan.edgeInt e)
  | .inr () => DigitWindows.dropZ L₀ a.coldEdge.cleared.val

/-- **The registered frames of a live plan**: the reference on the diagram of the plan
(`planDiagram`, #5531) with the registered matrices `planMatrix`, the point `origin` of the
original fibre, the room points `vertex` and the values `hotVal`, `singleVal` of the hot blocks
and the single-frame data. The readings at the mark are named inputs, one per kind:
* `arrows`: every arrow of the plan and the last arrow reads its integral matrix (worker-1's plan
  registration from `arrowOfHall_at_mark`, at room points framed by the plan);
* `hots`: every hot block reads its value (the restored opening of #5504 at the precision
  `L₀.len`);
* `singles`: every auxiliary column and cusp root reads its value (the tables of #5391). -/
def planRegistered (origin : Sol r.P.zeroPoint (r.P.Cover B.ring)) (embedding : k →+* qbar)
    (vertex : ∀ v, Sol ((SeedLines.markAtFibre R.lines R.frames levels origin).comp
      ((SeedLines.AtSpread.jointSpread R.lines R.frames levels e₀ he₀).centre v))
      (SeedLines.AtOrder.room R.lines R.frames levels e₀ he₀ v).E)
    (hotVal : ∀ c, ((planDiagram V σ hot aux roots).hot c).inc.Value)
    (singleVal : ∀ x, ((planDiagram V σ hot aux roots).single x).inc.Value)
    (arrows : ∀ α, SeedLines.ReadsAtMark R.lines R.frames levels e₀ he₀ origin vertex
      (SeedLines.SpreadIncidence.ofCentralArrow R.lines R.frames levels e₀ he₀ (planArrow V σ α))
      (planMatrix V σ hot aux roots α))
    (hots : ∀ c, SeedLines.ReadsAtMark R.lines R.frames levels e₀ he₀ origin vertex
      ((planDiagram V σ hot aux roots).hot c) (hotVal c))
    (singles : ∀ x, SeedLines.ReadsAtMark R.lines R.frames levels e₀ he₀ origin vertex
      ((planDiagram V σ hot aux roots).single x) (singleVal x)) :
    R.lines.RegisteredFrames R.frames levels e₀ he₀ :=
  SeedLines.RegisteredFrames.ofKinds (planDiagram V σ hot aux roots)
    (planMatrix V σ hot aux roots) origin embedding vertex hotVal singleVal arrows hots singles

end Horizontal.Sources
end
end SectionConjecture.LogBound.TorusSelection.Coverage
