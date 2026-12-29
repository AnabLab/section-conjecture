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

set_option genInjectivity false in
set_option genSizeOf false in
variable (a F levels e₀ he₀) in
/-- One occupied occurrence, its two endpoints and the ordered
section data. The disk hypothesis is the conclusion of
`OrderedTuple.display_disk`, evaluated at the original lift. -/
structure DisplayedHot (v₁ v₂ : Σ t, J t) (K' : ℕ) [Tangent.Current] where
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
  {Hl : Hall}
  dp : SectionPorts Hl Fc.O
  f : Pass (a.line v₁.1).cage.W Hl
  left : Hl.A →+* (a.line v₁.1).M.D.R
  pass : f.ψ = (a.line v₁.1).cage.baseHom.ψ.comp left
  /-- The zero section in the common spread, for the actual lifted arms. -/
  sections : ∀ i (arm : Arm (rooted Fc.C Fc.G.cusp ℓ.d) (Fc.O.B i) ℓ.d),
    (projection Fc.C Fc.G.cusp ℓ.d).comp (Fc.f i).ψ = arm.sq.openMap →
    spread.comp arm.sq.face = ((a.line v₁.1).M.D.toSpread.comp left).comp (dp.face i).ψ
  X : ArithmeticSystem 2 Hl (F v₁.1).I
  hX : X.Integral
  hX₁ : (F v₁.1).system = X.pull f
  reads : ∀ q : EmbeddingReturn Hl, Motion.liftTurn (Fc.A.tr (dp.route q)) = q.move X
  le₁ : K' ≤ levels v₁.1
  le₂ : K' ≤ levels v₂.1
  /-- The table must read the same precision even before reindexing. -/
  hK : K' ≤ tp.n
  {R : Type}
  [ring : CommRing R]
  [algebra : Algebra (Polynomial R) Fc.J.A]
  ev : Fc.J.A →+* R
  b : TupleIndex Fc.O → Fc.J.A
  χ : R →+* ℂ
  disk : χ.comp ev = σ₀.comp tp.β ∧
    (χ.comp ev).comp (algebraMap Fc.J.E Fc.J.A) = algebraMap Fc.J.E ℂ ∧
    ReadsTuple (J := Fc.J) (withArcs Fc.O (dp.arcs (f.lift s₁))) b χ ∧
    ∃ (Z : Set (TupleIndex Fc.O → ℂ)) (ρ η : ℝ), 0 < ρ ∧ 0 < η ∧
      Nonempty (DiskLift (J := Fc.J) ev Fc.C b χ Z η) ∧
      ∀ e, Nonempty (TupleDisk (O := withArcs Fc.O (dp.arcs (f.lift s₁))) (J := Fc.J)
        b Fc.f Fc.G.cusp ev Z ρ η e)

end SeedLines
end SectionConjecture.LogBound.TraceCharts
