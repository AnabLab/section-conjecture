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
  its vertex. The plan has no index for these: they are given as finite families. The tables
  of the registered reference (`TableAt`, #5391) supply them: for each `z : B₀ × Fin v.N`,
  `RootAt` gives a cusp root (`Roots := B₀ × Fin v.N`) and `ColumnAt` a tip column for each
  `k : ι₀ z.1` (`Aux := Σ z, ι₀ z.1`).

Coverage, by construction (`planDiagram_arrow`, `planDiagram_hot`): every arrow of the plan, the
last arrow and every fuel occurrence has an index. The instruction of the diagram
(`HDiagram.normalizes`) normalizes every central arrow and every hot block
(`HDiagram.arrow_normal`, `HDiagram.hot_normal`). Normalized arrows give `PlanNormal`, the premise
of (S1) (`planNormal_of_arrows`). A normalized hot block gives the clause `openings` of
`ticketGraph_eq` at its occurrence (`planTicketAt_openings`, from `Plan.openings_iff` and
`opening_of_frameChange`).

The results are `def`s rather than `theorem`s, as in `PlanArrows`: writing the `.olean` scans the
type of every public theorem, and this context is long.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors AlgebraicGeometry
open Matrix

noncomputable section

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {σ : k →+* ℂ} {O : OriginChart G}
  {s : V.family.Normalized O} {ι : Type} {z : ι → O.R}

/-- **An opening read in the frames of its ends.** If the change of frames `g₁`, `g₂` carries the
matrix `M` of a hot-to-seed arrow to `M₀` (`frameChange`), then, with the frame of the seed
reindexed by `ιx` as the frame of the hot vertex, the seed change times the opening read from `M`
times the inverse hot change is the opening read from `M₀`: the clause `openings` of
`ticketGraph_eq` at one occurrence. -/
theorem opening_of_frameChange {I₁ I₂ : Type} [Fintype I₁] [DecidableEq I₁] [Fintype I₂]
    [DecidableEq I₂] {K' n₁ n₂ : ℕ} (le₁ : K' ≤ n₁) (le₂ : K' ≤ n₂) (g₁ : GL I₁ (ZMod (2 ^ n₁)))
    (g₂ : GL I₂ (ZMod (2 ^ n₂))) (ιx : I₂ ≃ I₁) (M M₀ : Matrix I₂ I₁ (ZMod (2 ^ K')))
    (h : frameChange le₁ le₂ g₁ g₂ M = M₀) (seed arrow arrow₀ : GL I₁ (ZMod (2 ^ K')))
    (hseed : seed.val = (reduce le₂ g₂).val.submatrix ιx.symm ιx.symm)
    (harrow : arrow.val = M.submatrix ιx.symm id)
    (harrow₀ : arrow₀.val = M₀.submatrix ιx.symm id) :
    seed * arrow * (reduce le₁ g₁)⁻¹ = arrow₀ := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, hseed, harrow, harrow₀, ← h, frameChange_eq_mul_inv,
    ← Matrix.submatrix_mul _ _ _ _ _ ιx.symm.bijective]
  conv_lhs => rw [← Matrix.submatrix_id_id ((reduce le₁ g₁)⁻¹ : GL I₁ (ZMod (2 ^ K'))).val]
  rw [← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id]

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

namespace HDiagram

variable (Dh : a.HDiagram F levels e₀ he₀)

/-- **An instruction normalizing an H diagram normalizes each of its central arrows.** -/
theorem arrow_normal (δ : a.TicketInstruction F levels e₀ he₀)
    (u₀ : AtOrder.joint a F levels e₀ he₀ →+* qbar)
    (hδ : δ.Normalizes Dh.diagram fun α => (Dh.inc α).inc.read u₀)
    (u : AtOrder.joint a F levels e₀ he₀ →+* qbar) (f : Dh.Arr) :
    (ReadIncidence.ofCentralArrow a F levels e₀ he₀ (Dh.arrow f)).act (δ.shift.raw u)
        ((ReadIncidence.ofCentralArrow a F levels e₀ he₀ (Dh.arrow f)).read u) =
      (ReadIncidence.ofCentralArrow a F levels e₀ he₀ (Dh.arrow f)).read u₀ :=
  hδ u (.inl f)

/-- **An instruction normalizing an H diagram normalizes each of its hot incidences.** -/
theorem hot_normal (δ : a.TicketInstruction F levels e₀ he₀)
    (u₀ : AtOrder.joint a F levels e₀ he₀ →+* qbar)
    (hδ : δ.Normalizes Dh.diagram fun α => (Dh.inc α).inc.read u₀)
    (u : AtOrder.joint a F levels e₀ he₀ →+* qbar) (h : Dh.Hot) :
    (Dh.hot h).inc.act (δ.shift.raw u) ((Dh.hot h).inc.read u) = (Dh.hot h).inc.read u₀ :=
  hδ u (.inr (.inl h))

end HDiagram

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
  hot c := SeedLines.SpreadIncidence.ofCentralArrow R.lines R.frames levels e₀ he₀ (hot c).2
  hot_equivariant c := SeedLines.SpreadIncidence.ofCentralArrow_equivariant (hot c).2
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
    ((planDiagram V σ hot aux roots).inc (.inr (.inl c))).inc =
      SeedLines.ReadIncidence.ofCentralArrow R.lines R.frames levels e₀ he₀ (hot c).2 :=
  rfl

set_option linter.defProp false in
set_option linter.unusedSectionVars false in
/-- **Normalized arrows give `PlanNormal`.** If the changes `g` carry the reading of every
arrow of the diagram at `u` to that at `u₀` (`HDiagram.arrow_normal` for an instruction that
normalizes `planDiagram`), then `PlanNormal` holds (the premise of (S1), `planTicketAt_inside`,
`planTicketAt_last`). -/
def planNormal_of_arrows (g : R.lines.VertexChanges R.frames levels)
    (u u₀ : SeedLines.AtOrder.joint R.lines R.frames levels e₀ he₀ →+* qbar)
    (h : ∀ α, (SeedLines.ReadIncidence.ofCentralArrow R.lines R.frames levels e₀ he₀
        ((planDiagram V σ hot aux roots).arrow α)).act g
        ((SeedLines.ReadIncidence.ofCentralArrow R.lines R.frames levels e₀ he₀
          ((planDiagram V σ hot aux roots).arrow α)).read u) =
      (SeedLines.ReadIncidence.ofCentralArrow R.lines R.frames levels e₀ he₀
        ((planDiagram V σ hot aux roots).arrow α)).read u₀) :
    PlanNormal V σ g u u₀ :=
  h

set_option linter.defProp false in
set_option linter.unusedSectionVars false in
/-- **The clause `openings` from the hot block at one occurrence.** At a code `c`, let the hot
arrow go from the vertex of the plan at `fuelNode c` to a cusp vertex `v₂`, with matrices `M` at
the ticket `u` and `M₀` at `u₀` at the precision `L₀.len`, and let the changes `g` carry `M` to
`M₀` (`HDiagram.hot_normal`). If the opening `o` at that vertex has the seed change of `g`
at `v₂` and the opening read from `M`, and `o₀` the opening read from `M₀` (reindexed by `ιx`),
then the clause `openings` of `ticketGraph_eq` holds at `c` for the tickets at `u` and `u₀`. -/
def planTicketAt_openings (g g₀ : R.lines.VertexChanges R.frames levels)
    (o o₀ : ∀ n : s.plan.Node, OpeningFrames L₀ (s.plan.nodeIx n))
    (u u₀ : SeedLines.AtOrder.joint R.lines R.frames levels e₀ he₀ →+* qbar)
    (c : s.plan.tree.Code) {v₂ : (S.withDesks H (ι ⊕ (s.plan.Node ⊕ Unit))).Seed}
    (w₂ : Routes.Vertex ((S.withDesks H (ι ⊕ (s.plan.Node ⊕ Unit))).E v₂)
      ((S.withDesks H (ι ⊕ (s.plan.Node ⊕ Unit))).A v₂)
      ((S.withDesks H (ι ⊕ (s.plan.Node ⊕ Unit))).depth v₂))
    (le₂ : L₀.len ≤ levels v₂) (ιx : (R.frames v₂).I ≃ (s.plan.nodeIx (s.plan.fuelNode c)).α)
    (M M₀ : Matrix (R.frames v₂).I (s.plan.nodeIx (s.plan.fuelNode c)).α (ZMod (2 ^ L₀.len)))
    (hM : frameChange (V.le (.inl (s.plan.fuelNode c))) le₂
      (g _ (V.vtx (.inl (s.plan.fuelNode c)))) (g v₂ w₂) M = M₀)
    (hseed : (o (s.plan.fuelNode c)).seed.val =
      (reduce le₂ (g v₂ w₂)).val.submatrix ιx.symm ιx.symm)
    (harrow : (o (s.plan.fuelNode c)).arrow.val = M.submatrix ιx.symm id)
    (harrow₀ : (o₀ (s.plan.fuelNode c)).arrow.val = M₀.submatrix ιx.symm id) :
    (s.plan.openingAt L₀ (planTicketAt V σ g o u).frames c).seed *
        (s.plan.openingAt L₀ (planTicketAt V σ g o u).frames c).arrow *
        (s.plan.openingAt L₀ (planTicketAt V σ g o u).frames c).hot⁻¹ =
      (s.plan.openingAt L₀ (planTicketAt V σ g₀ o₀ u₀).frames c).arrow :=
  (s.plan.openings_iff L₀ (planNodeChanges V g) (planNodeChanges V g₀) o o₀ _ _ c).mpr
    (opening_of_frameChange _ le₂ _ _ ιx M M₀ hM _ _ _ hseed harrow harrow₀)

end Horizontal.Sources
end
end SectionConjecture.LogBound.TorusSelection.Coverage
