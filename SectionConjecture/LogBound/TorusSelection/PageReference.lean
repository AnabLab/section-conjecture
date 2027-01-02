import SectionConjecture.LogBound.TorusSelection.PlanArrows
import SectionConjecture.LogBound.TraceCharts.MarkedInstruction
import SectionConjecture.LogBound.SeedEstimates.AssignedPage

/-! # The assigned page at a registered reference of the plan -/

set_option autoImplicit false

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
  {pl : CentralPlan (admissible d₀ Ts.selection) D Yp Fl s} (a : DisplayColumns pl)

variable {ι : Type} [Finite ι] (A : Sources (admissible d₀ Ts.selection) D ι) {H : Horizontal B}
  (E : H.Placement D.1) {S : SeedInput B ε} (Y : SeedSystems S H.emb)
  {r : (S.withDesks H (ι ⊕ (s.plan.Node ⊕ Unit))).joint.OnCover l.sectionAtZero
    (fun g : e.Y => g.val) H.emb}
  (R : (A.systemsWith E (planFrames a) Y).Realization r)

private abbrev markVertices (I : SeedInput B ε) (i : I.Seed) :=
  Routes.Vertex (I.E i) (I.A i) (I.depth i)

variable [Fintype (S.withDesks H (ι ⊕ (s.plan.Node ⊕ Unit))).Seed]
  [DecidableEq (S.withDesks H (ι ⊕ (s.plan.Node ⊕ Unit))).Seed]
  [∀ i, Fintype (markVertices (S.withDesks H (ι ⊕ (s.plan.Node ⊕ Unit))) i)]
  [∀ i, DecidableEq (markVertices (S.withDesks H (ι ⊕ (s.plan.Node ⊕ Unit))) i)]
  [Nontrivial (r.P.Cover B.ring)]
  {levels : (S.withDesks H (ι ⊕ (s.plan.Node ⊕ Unit))).Seed → ℕ} {e₀ : ℕ+}
  {he₀ : ∀ i, Nat.card (GL (R.frames i).I (ZMod (2 ^ levels i))) ∣ e₀.val}

variable {a A E Y R} {L₀ : Region}
  (V : R.lines.VertexSeats levels (planSlot (s := s) (S := S) (H := H) (ι := ι)) L₀.len)
  (σ : ∀ α : s.plan.Edge ⊕ Unit, R.lines.DeskSeat R.frames levels e₀ he₀
    (v₁ := V.vertex (arrSrc α)) (v₂ := V.vertex (arrTgt α)) (V.hc (arrSrc α)) (V.hc (arrTgt α)))

open SeedLines
open SeedEstimates.RootedSweep SeedEstimates
open SeedEstimates.CircleSeed.GeometricTree.Ordinary.DisplayColumns
open DigitWindows

variable (p₀ : R.lines.RegisteredFrames R.frames levels e₀ he₀)

set_option genInjectivity false in
set_option genSizeOfSpec false in
/-- Use the registered value of every edge, including the last display.
The vertex seats supply the precision at both ends. -/
structure ReadsPlan : Prop where
  edges : ∀ e, p₀.HasReading (planInc (L₀ := L₀) V σ (.inl e)) (dropZ L₀ (s.plan.edgeInt e))
  cold : p₀.HasReading (planInc (L₀ := L₀) V σ (.inr ())) (dropZ L₀ a.coldEdge.cleared.val)

variable {V σ p₀}

namespace ReadsPlan

variable (σ₀ : qbar →+* ℂ) (hσ : σ₀.comp p₀.embedding = H.emb)

set_option quotPrecheck false in
local notation "ref₀" => (p₀.markedInstruction σ₀ hσ).ref.toRingHom
set_option maxHeartbeats 400000 in
set_option linter.defProp false in
/-- The reference equations used to choose the cyclic pattern. The
openings can be specified after the simultaneous reference is fixed. -/
def reference (h : ReadsPlan (L₀ := L₀) V σ p₀)
    (g : R.lines.VertexChanges R.frames levels)
    (op : ∀ n : s.plan.Node, OpeningFrames L₀ (s.plan.nodeIx n)) :
    PlanReference (L₀ := L₀) V σ g op ref₀ :=
  planTicketAt_reference_of_reads (L₀ := L₀) V σ g op
    (fun e => (h.edges e).at_marked σ₀ hσ) (h.cold.at_marked σ₀ hσ)

end ReadsPlan

variable (p₀) (d₁ : AssignedPage a)
set_option quotPrecheck false in
local notation "bound₁" => d₁.band.preimage d₁.scale

set_option genInjectivity false in
set_option genSizeOfSpec false in
/-- An embedding and one dock at every vertex, with compatible desk
readings and a single ticket built from the displayed openings. -/
structure ReferenceData (Emb : Type*) (Extends : Emb → Prop)
    (Dock Seat : Type*) (Desk : Seat → Type*) (Reads : ∀ v, Desk v → Prop)
    (Change Opening : Type*) (Matches : ∀ e, Extends e → ∀ v, Desk v → Change → Opening → Prop) where
  σ₀ : Emb
  hσ : Extends σ₀
  dock : Dock
  seats : Seat
  desk : Desk seats
  readings : Reads seats desk
  change : Change
  openings : Opening
  ticket : Matches σ₀ hσ seats desk change openings

set_option maxHeartbeats 400000 in
/-- An assigned page belongs to this diagram only when its actual raw
ticket is formed from the reference projections. The hot comparison
also identifies the openings at that same reference. -/
abbrev PageReference :=
  ReferenceData (qbar →+* ℂ) (fun σ₀ => σ₀.comp p₀.embedding = H.emb)
    (∀ x : Σ t, markVertices (S.withDesks H (ι ⊕ (s.plan.Node ⊕ Unit))) t,
      GL (R.frames x.1).I ℤ_[2])
    (R.lines.VertexSeats levels
      (planSlot (s := s) (S := S) (H := H) (ι := ι)) (bound₁).len)
    (fun seats => ∀ α : s.plan.Edge ⊕ Unit, R.lines.DeskSeat R.frames levels e₀ he₀
      (v₁ := seats.vertex (arrSrc α)) (v₂ := seats.vertex (arrTgt α))
      (seats.hc (arrSrc α)) (seats.hc (arrTgt α)))
    (fun seats desk => ReadsPlan (L₀ := bound₁) seats desk p₀)
    (R.lines.VertexChanges R.frames levels)
    (∀ n : s.plan.Node, OpeningFrames (bound₁) (s.plan.nodeIx n))
    (fun σ₀ hσ seats desk change openings =>
      d₁.raw = planTicketAt (L₀ := bound₁) seats desk change openings
        (p₀.markedInstruction σ₀ hσ).ref.toRingHom)

end Horizontal.Sources
end
end SectionConjecture.LogBound.TorusSelection.Coverage
