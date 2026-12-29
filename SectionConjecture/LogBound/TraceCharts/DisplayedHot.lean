import SectionConjecture.LogBound.TraceCharts.HotBridge
import SectionConjecture.LogBound.TraceCharts.CuspSheet
import SectionConjecture.LogBound.TraceCharts.SeedCuspChange
import SectionConjecture.LogBound.TraceCharts.SeedRoute
import SectionConjecture.LogBound.TraceCharts.DisplayLine
import SectionConjecture.LogBound.SeedEstimates.OpeningLeaf

/-!
# The data of a displayed hot incidence

Trmark 189–211, 299–318, 370–395. The two projections use the
same joint point. The entire displayed record includes its map to
the spread and all its named centres. The right vertex is the actual
zero of the issued row, and the table keeps its original coordinates.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors AlgebraicGeometry
open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration Tangent Transport
open SeedEstimates.CircleSeed.GeometricTree SeedEstimates.CircleSeed.GeometricTree.Ordinary
open SeedEstimates.CircleSeed.GeometricTree.Ordinary.SectionPorts
open SeedEstimates.RootedSweep SeedEstimates.RootedSweep.RoomCap SeedEstimates.GeneratingLine
open SeedEstimates.ArchSlice MarkedCharts.HallFrames SeedEstimates.CuspLine EtalePathAction
open HodgeBounds.FourierGates

attribute [local instance] SeedEstimates.CircleSeed.GeometricTree.Ordinary.SectionPorts.hotDigit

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

/-- The actual lift and all its prescribed arms at the original point. -/
def DisplayedDisk {i : Type} [Fintype i] [DecidableEq i] {nc bound : ℕ}
    (Fc : FrameCover i nc bound) {Hl : Hall} (dp : SectionPorts Hl Fc.O)
    (mark : Hl.Mark) (x : Fc.J.A →+* ℂ) : Prop :=
  ∃ (R : Type) (_ring : CommRing R) (_alg : Algebra (Polynomial R) Fc.J.A)
    (ev : Fc.J.A →+* R) (b : TupleIndex Fc.O → Fc.J.A) (χ : R →+* ℂ),
    χ.comp ev = x ∧
    (χ.comp ev).comp (algebraMap Fc.J.E Fc.J.A) = algebraMap Fc.J.E ℂ ∧
    ReadsTuple (J := Fc.J) (withArcs Fc.O (dp.arcs mark)) b χ ∧
    ∃ (Z : Set (TupleIndex Fc.O → ℂ)) (ρ η : ℝ), 0 < ρ ∧ 0 < η ∧
      Nonempty (DiskLift (J := Fc.J) ev Fc.C b χ Z η) ∧
      ∀ e, Nonempty (TupleDisk (O := withArcs Fc.O (dp.arcs mark)) (J := Fc.J)
        b Fc.f Fc.G.cusp ev Z ρ η e)

set_option maxHeartbeats 400000 in
set_option genInjectivity false in
set_option genSizeOf false in
set_option genSizeOfSpec false in
variable (a F levels e₀ he₀) in
/-- The two positions, the original ticket and its table on the displayed line. -/
structure DisplayedRow (v₁ v₂ : Σ t, J t) (K' : ℕ) [Tangent.Current] where
  /-- This is the zero of the row in the same displayed ordering. -/
  length : ℕ
  pr : Fin (length + 1) → J v₂.1
  first : pr 0 = v₂.2
  cusp : (a.line v₂.1).M.centre (pr 0) = (a.line v₂.1).M.cusp
  hc : (a.line v₁.1).M.centre v₁.2 ∉ (a.line v₁.1).M.line.holes
  ticket : AtOrder.joint a F levels e₀ he₀ →+* qbar
  σ₀ : qbar →+* ℂ
  s₁ : (a.line v₁.1).cage.W.Mark
  tip : ((σ₀.comp ticket).comp (a.actualDesk F levels e₀ he₀ v₁ v₂).κ).comp
    ((a.actualDesk F levels e₀ he₀ v₁ v₂).tipBase hc) =
      ((a.line v₁.1).cage.W.loc s₁).toRingHom
  {Nc bound : ℕ}
  Fc : FrameCover (F v₁.1).I Nc bound
  spread : Fc.J.A →+* B.ring
  coord : Fin (length + 1) → Fc.J.A
  /-- Equality of the full record, before projecting the deck indices. -/
  record :
    (⟨(a.line v₂.1).hall, (a.line v₂.1).cage, F v₂.1, (a.line v₂.1).M.D.toSpread,
       (a.line v₂.1).M.cusp, (a.line v₂.1).M.centre ∘ pr⟩ :
      Σ A : Hall, Σ D : Cage A, Σ _ : SeedFrames D.W,
        (A.A →+* B.ring) × A.A × (Fin (length + 1) → A.A)) =
      ⟨Fc.J, Fc.C, Fc.toSeedFrames, spread, 0, coord⟩
  {ℓ : PrescribedBranch ℂ}
  {σq : qbar →+* ℂ}
  {Kr : Region}
  w : SeedEstimates.ArchSlice.Wire ⟨Groups.FI.of (F v₁.1).I, Kr⟩ ℓ σq
  tp : TablePoint Fc.G w
  issued : SeedEstimates.ArchSlice.Wire.Ticket (LetterTable.write w tp.rows)
  [domain : IsDomain w.S.A]
  {bottom : ℕ}
  pos : 1 ≤ bottom
  fit : bottom ≤ levels v₂.1
  bottom_eq : w.S = (a.line v₂.1).M.D.bottom (a.line v₂.1).M.line
    (a.line v₂.1).M.cusp ((F v₂.1).level bottom)
  chart : HEq w.M ((a.line v₂.1).seedMarked (he₀ v₂.1) pos fit
    ((AtOrder.base a F levels e₀ he₀ ticket).comp (a.coverBase v₂.1)))
  axes : HEq w.U ((a.line v₂.1).seedCoords (F v₂.1) bottom)
  level : tp.n = levels v₂.1
  original : (∀ x, HEq (tp.table.base x) x) ∧ (∀ x, HEq (tp.table.line x) x) ∧
    (∀ x, HEq (tp.table.read x) x) ∧ (∀ g, HEq (tp.table.deck.symm g) g)
  /-- The base of this table point, as in `BeltSource.tablePoint`. -/
  origin : tp.β = w.M.q.comp tp.table.base.symm.toRingHom

set_option maxHeartbeats 400000 in
set_option genInjectivity false in
set_option genSizeOf false in
set_option genSizeOfSpec false in
/-- Section and disk for one fixed row, sharing the same horizontal lift. -/
structure DisplayedSection {v₁ v₂ : Σ t, J t} {K' : ℕ} [Tangent.Current]
    (r : a.DisplayedRow F levels e₀ he₀ v₁ v₂ K') (Hl : Hall) where
  dp : SectionPorts Hl r.Fc.O
  f : Pass (a.line v₁.1).cage.W Hl
  left : Hl.A →+* (a.line v₁.1).M.D.R
  X : ArithmeticSystem 2 Hl (F v₁.1).I

/-- The face maps and the arithmetic return are those of the same sections.
The bounds include the precision read on the original table. -/
def DisplayedSection.Valid {v₁ v₂ : Σ t, J t} {K' : ℕ} [Tangent.Current]
    {r : a.DisplayedRow F levels e₀ he₀ v₁ v₂ K'} {Hl : Hall}
    (b : DisplayedSection r Hl) : Prop :=
  b.f.ψ = (a.line v₁.1).cage.baseHom.ψ.comp b.left ∧
  (∀ i (arm : Arm (rooted r.Fc.C r.Fc.G.cusp r.ℓ.d) (r.Fc.O.B i) r.ℓ.d),
    (projection r.Fc.C r.Fc.G.cusp r.ℓ.d).comp (r.Fc.f i).ψ = arm.sq.openMap →
    r.spread.comp arm.sq.face = ((a.line v₁.1).M.D.toSpread.comp b.left).comp (b.dp.face i).ψ) ∧
  b.X.Integral ∧ (F v₁.1).system = b.X.pull b.f ∧
  (∀ q : EmbeddingReturn Hl, Motion.liftTurn (r.Fc.A.tr (b.dp.route q)) = q.move b.X) ∧
  K' ≤ levels v₁.1 ∧ K' ≤ levels v₂.1 ∧ K' ≤ r.tp.n ∧
  DisplayedDisk r.Fc b.dp (b.f.lift r.s₁) (r.σ₀.comp r.tp.β)

set_option maxHeartbeats 400000 in
set_option genInjectivity false in
set_option genSizeOf false in
set_option genSizeOfSpec false in
variable (a F levels e₀ he₀) in
/-- The installed row together with the section at its ordinary endpoint.
The same section is used for the transport and on the disk. -/
structure DisplayedHot (v₁ v₂ : Σ t, J t) (K' : ℕ) [Tangent.Current]
    extends a.DisplayedRow F levels e₀ he₀ v₁ v₂ K' where
  {Hl : Hall}
  data : DisplayedSection toDisplayedRow Hl
  valid : data.Valid

namespace DisplayedHot

variable {v₁ v₂ : Σ t, J t} {K' : ℕ} [Tangent.Current] (x : a.DisplayedHot F levels e₀ he₀ v₁ v₂ K')

abbrev dp := x.data.dp
abbrev f := x.data.f
abbrev left := x.data.left
abbrev X := x.data.X

omit [Fintype S] [∀ i, Fintype (J i)] in
include x in
theorem le₁ : K' ≤ levels v₁.1 := x.valid.2.2.2.2.2.1
omit [Fintype S] [∀ i, Fintype (J i)] in
include x in
theorem le₂ : K' ≤ levels v₂.1 := x.valid.2.2.2.2.2.2.1
omit [Fintype S] [∀ i, Fintype (J i)] in
theorem hK : K' ≤ x.tp.n := x.valid.2.2.2.2.2.2.2.1

end DisplayedHot
end SeedLines
end SectionConjecture.LogBound.TraceCharts
