import SectionConjecture.LogBound.TorusSelection.ReferenceEdges

/-!
# The registered plan at the original marked lift

Trmark 188–220 and 299–318. Each node and the output use the ordinary
vertex of their own horizontal factor. The matrices in the registration
are reductions of the integral arrows of that plan and the cleared last
arrow. The remaining slots may depend on the common ticket.
-/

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

open SeedLines

variable {n : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim)}
    (hr : (S.withDesks H (ι ⊕ (s.plan.Node ⊕ Unit))).Translated H.emb n r)
    (origin : Sol r.P.zeroPoint (r.P.Cover B.ring))
    (m₀ : D.1.Mark) (hm : D.1.eval m₀ = H.emb.comp
      ((r.P.fibreEquiv B.ring origin).toRingHom.comp (H.spec.comp E.ψ)))
    (embedding : k →+* qbar) (σ₀ : qbar →+* ℂ) (hσ : σ₀.comp embedding = H.emb)

variable (R) in
/-- The sole vertex of each plan factor is ordinary. Only the
precision inequality on those factors is needed. -/
def originalSeats (le : ∀ i, L₀.len ≤ levels (planSlot (s := s) (S := S)
    (H := H) (ι := ι) i)) :
    R.lines.VertexSeats levels (planSlot (s := s) (S := S) (H := H) (ι := ι)) L₀.len where
  vtx _ := .inl ()
  hc i := A.reference_ordinary E (planFrames a) Y R hr (.inr i) (.inl ())
  le := le

/-- Choose the pair desk of each arrow over the same original point. -/
def originalDesks (α : s.plan.Edge ⊕ Unit) :
    R.lines.DeskSeat R.frames levels e₀ he₀
      (v₁ := V.vertex (arrSrc α)) (v₂ := V.vertex (arrTgt α))
      (V.hc (arrSrc α)) (V.hc (arrTgt α)) :=
  R.lines.referenceSeat R.frames levels e₀ he₀ origin
    (v₁ := V.vertex (arrSrc α)) (v₂ := V.vertex (arrTgt α)) (V.hc (arrSrc α)) (V.hc (arrTgt α))

local notation "desk₀" => originalDesks (he₀ := he₀) V origin
local notation "p₀" => A.frameOrigin E (planFrames a) Y R (he₀ := he₀) origin hr m₀ hm embedding σ₀ hσ

variable (hot : ∀ c : s.plan.tree.Code,
    Σ v₂, R.lines.CentralArrow R.frames levels e₀ he₀ (V.vertex (.inl (s.plan.fuelNode c))) v₂)
  {Aux : Type} [Fintype Aux] (aux : Aux → Σ v, R.lines.TipColumn R.frames levels e₀ he₀ v)
  {Roots : Type} [Fintype Roots]
  (roots : Roots → Σ v, (EtSite (Sp (R.lines.actualDesk R.frames levels e₀ he₀ v v).R₀)).pt)

set_option linter.defProp false in
set_option maxHeartbeats 400000 in
/-- All the arrows read their prescribed integral matrices at once,
including the last edge into the output. -/
def original_arrows (α : s.plan.Edge ⊕ Unit) :
    ReadsAtMark R.lines R.frames levels e₀ he₀ origin (p₀).vertex
      (SpreadIncidence.ofCentralArrow R.lines R.frames levels e₀ he₀ (planArrow V (desk₀) α))
      (planMatrix V (desk₀) hot aux roots α) := by
  cases α with
  | inl e =>
    have key := A.reference_edge E (planFrames a) Y R (he₀ := he₀) origin hr m₀ hm embedding σ₀ hσ
      (.inr (.inl (s.plan.edgeSrc e))) (.inr (.inl (s.plan.edgeTgt e)))
      (j₁ := V.vtx (.inl (s.plan.edgeSrc e))) (j₂ := V.vtx (.inl (s.plan.edgeTgt e)))
      (V.hc (.inl (s.plan.edgeSrc e))) (V.hc (.inl (s.plan.edgeTgt e)))
      (V.le (.inl (s.plan.edgeSrc e))) (V.le (.inl (s.plan.edgeTgt e)))
      (s.plan.edgeInt e) (s.plan.edge_route planInputs e)
    exact key
  | inr out =>
    cases out
    have key := A.reference_edge E (planFrames a) Y R (he₀ := he₀) origin hr m₀ hm embedding σ₀ hσ
      (.inr (.inl (.inl ()))) (.inr (.inr ()))
      (j₁ := V.vtx (.inl (.inl ()))) (j₂ := V.vtx (.inr ()))
      (V.hc (.inl (.inl ()))) (V.hc (.inr ()))
      (V.le (.inl (.inl ()))) (V.le (.inr ()))
      a.coldEdge.cleared.val
      (fun u v r => Arrow.cleared_route a.cold.agrees s.sourceVertex a.outputVertex u v r)
    exact key

/-- Register the actual plan on the given finite family of hot arrows,
tip columns and cusp roots. These may be chosen after the ticket. -/
def originalFrames : R.lines.RegisteredFrames R.frames levels e₀ he₀ :=
  (p₀).register (planDiagram V (desk₀) hot aux roots)
    (planMatrix V (desk₀) hot aux roots)
    (original_arrows V hr origin m₀ hm embedding σ₀ hσ hot aux roots)

local notation "fr₀" => originalFrames (he₀ := he₀) V hr origin m₀ hm embedding σ₀ hσ hot aux roots

set_option linter.defProp false in
set_option maxHeartbeats 400000 in
/-- On the original lift, the marked ticket has all the prescribed
readings required for the reference plan, at exactly its chosen region. -/
def original_readings :
    (fr₀).origin = origin ∧
    ((fr₀).markedInstruction σ₀ hσ).ref.toRingHom = (p₀).ticket ∧
    (∀ e, (fr₀).HasReading (planInc (L₀ := L₀) V (desk₀) (.inl e))
      (DigitWindows.dropZ L₀ (s.plan.edgeInt e))) ∧
    (fr₀).HasReading (planInc (L₀ := L₀) V (desk₀) (.inr ()))
      (DigitWindows.dropZ L₀ a.coldEdge.cleared.val) :=
  ⟨rfl, (p₀).register_ticket (planDiagram V (desk₀) hot aux roots)
    (planMatrix V (desk₀) hot aux roots)
    (original_arrows V hr origin m₀ hm embedding σ₀ hσ hot aux roots),
    fun e => ⟨.inl (.inl e), rfl, HEq.rfl⟩, ⟨.inl (.inr ()), rfl, HEq.rfl⟩⟩

variable (dh : ∀ c : s.plan.tree.Code, Σ v₂, R.lines.DisplayedHot R.frames levels e₀ he₀
    (V.vertex (.inl (s.plan.fuelNode c))) v₂ L₀.len)
  (o : ∀ c, SeedLines.HotOpening (dh c).2)

local notation "actual₀" => originalFrames (he₀ := he₀) V hr origin m₀ hm embedding σ₀ hσ
  (displayedArrows V dh o) aux roots

set_option linter.defProp false in
set_option maxHeartbeats 400000 in
/-- Register the opening at a fuel occurrence on the same ticket as
the plan. Its two vertices are the plan input and the closed seed.
Only the seed comparison drops out of the restored matrix. -/
def original_opening (c : s.plan.tree.Code)
    (ht : (dh c).2.ticket = (p₀).ticket) (hσ₀ : (dh c).2.σ₀ = σ₀)
    (hs : (dh c).2.s₁ = R.lines.referenceMark R.frames levels e₀ he₀ origin
      (V.vertex (.inl (s.plan.fuelNode c))) (dh c).2.hc) :
    (actual₀).HasReading (o c).slot.1.inc
      (restoredOpenings V (desk₀) aux roots dh o
        (fun i => (p₀).change (V.vertex (.inl (s.plan.fuelNode i)))) c) := by
  have read := (p₀).registered_hot (planDiagram V (desk₀) (displayedArrows V dh o) aux roots)
    (planMatrix V (desk₀) (displayedArrows V dh o) aux roots)
    (original_arrows (he₀ := he₀) (L₀ := L₀) V hr origin m₀ hm embedding σ₀ hσ
      (displayedArrows V dh o) aux roots)
    (o c) (.inr (.inl c)) (planDiagram_hot V (desk₀) (displayedArrows V dh o) aux roots c) ht hσ₀ hs
  exact read

end Horizontal.Sources
end
end SectionConjecture.LogBound.TorusSelection.Coverage
