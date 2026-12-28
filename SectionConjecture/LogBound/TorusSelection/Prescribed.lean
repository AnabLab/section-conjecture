import SectionConjecture.LogBound.JointPlan.Centres.PairedRootReturns
import SectionConjecture.LogBound.TorusSelection.RealizedTickets
import SectionConjecture.LogBound.SeedEstimates.TicketEnds
import SectionConjecture.LogBound.MarkedCharts.DeskReturn
import SectionConjecture.LogBound.TraceCharts.GraphAssembly

/-!
# Read the ordinary graph return at the prescribed desk marks

Trmark 189–211 and 372–379. Choose the embedding on the common base before
the desk return. Keep the projected route and its two changes of marks for
all subsequent levels and choices of tickets.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusSelection.Coverage

open SAV AV Vertical TorusCharts TorusCharts.Centre
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open TorusLevels OAI.NumberTheory.Transcendence.Groups JointPlan.Centres
open TraceCharts MarkedCharts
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
open SeedEstimates.CircleSeed.GeometricTree.Ordinary

attribute [local instance] Clarity.holds

namespace Horizontal.Placement

variable [Tangent.Current] {K₀ : IntermediateField ℚ ℂ} {P : MarkedSystems.Desk K₀ → Prop}
    {ok : Inputs P} {D : Subtype P} {s : LivePlan ok D} {h d r₀ : ℕ}
    {Z : Panel 2 D.1 (PeriodFlags.Ix h d r₀)} {F : ModuleFlag K₀ (PeriodFlags.Ix h d r₀)}
    {plan : CentralPlan ok D Z F s} (a : plan.ArithmeticMarking)
    {H : Horizontal B} (E : H.Placement D.1)

variable {S : SeedInput B ε} (Y : SeedSystems S H.emb)
    {r : (S.addHorizontal H).joint.OnCover l.sectionAtZero (fun g : e.Y => g.val) H.emb}
    (R : ((E.marked a).adjoin Y).Realization r)

private abbrev deskSlot (S : SeedInput B ε) (H : Horizontal B) :
    (S.addHorizontal H).Seed := none

local notation "extra" => deskSlot S H
local instance deskRing : CommRing ((S.addHorizontal H).T extra) := H.ring
local instance deskDomain : IsDomain ((S.addHorizontal H).T extra) := H.domain


omit [Algebra.IsAlgebraic ℚ k] in
/-- Read the transport in prescribed desk marks along the prescribed desk route.
Both changes of marking are dyadic before choosing the level of either ticket.
The route equality keeps track of the projected path between the two locations. -/
theorem prescribed {j i : ℕ} (hi : i ≤ j) (v w : (R.lines.line extra).cage.W.Mark)
    (q : (R.lines.line extra).cage.W.Route
      ((R.lines.line extra).cage.W.loc v) ((R.lines.line extra).cage.W.loc w))
    (z : Line ((R.lines.line extra).cage.W.loc (R.lines.line extra).cage.W.zero).toRingHom
      ((R.lines.line extra).cage.W.loc w).toRingHom)
    (x : (R.lines.line extra).cage.W.Fiber v ((R.frames extra).level j))
    (y : (R.lines.line extra).cage.W.Fiber w ((R.frames extra).level j)) :
    let π := DeskProjection.projection (R.line extra).cage
    let ρ := ((E.marked a).toDesk Y R).comp (R.line extra).cage.gate
    let v₀ := ρ.lift (π.lift v)
    let w₀ := ρ.lift (π.lift w)
    let path := ρ.sendLift (π.lift v) (π.lift w) (π.sendLift v w q)
    ∀ (u t : D.1.Mark) (ev : D.1.loc u = D.1.loc v₀) (ew : D.1.loc w₀ = D.1.loc t)
      (r₁ : D.1.Route (D.1.loc u) (D.1.loc t)),
      r₁ = ((D.1.dock ev).trans path).trans (D.1.dock ew) →
      GeneralLinearGroup.map (PadicInt.toZModPow i) (a.input u t r₁) =
        GeneralLinearGroup.map (PadicInt.toZModPow i) (a.input w₀ t (D.1.dock ew)) *
          ((E.pair a Y R j).readTickets v w q z x y hi *
            GeneralLinearGroup.map (PadicInt.toZModPow i) (a.input u v₀ (D.1.dock ev))) := by
  intro π ρ v₀ w₀ path u t ev ew r₁ hr
  exact a.change_ends v₀ w₀ path u t ev ew r₁ hr (E.read a Y R hi v w q z x y)

/-- Both endpoint corrections are chosen before the levels and the tickets. -/
def ReadsReturn (p₀ : EmbeddingReturn (R.line extra).cage.W)
    (q : EmbeddingReturn D.1) : Prop :=
    let π := DeskProjection.projection (R.line extra).cage
    let ρ := ((E.marked a).toDesk Y R).comp (R.line extra).cage.gate
    let v := ρ.lift (π.lift p₀.x)
    let w := ρ.lift (π.lift p₀.y)
    ∃ (ev : D.1.loc q.x = D.1.loc v) (ew : D.1.loc w = D.1.loc q.y),
      ∀ {j i : ℕ} (hi : i ≤ j)
        (z : Line ((R.line extra).cage.W.loc (R.line extra).cage.W.zero).toRingHom
          ((R.line extra).cage.W.loc p₀.y).toRingHom)
        (x : (R.lines.line extra).cage.W.Fiber p₀.x ((R.frames extra).level j))
        (y : (R.lines.line extra).cage.W.Fiber p₀.y ((R.frames extra).level j)),
        GeneralLinearGroup.map (PadicInt.toZModPow i) (a.input q.x q.y q.route) =
          GeneralLinearGroup.map (PadicInt.toZModPow i) (a.input w q.y (D.1.dock ew)) *
            ((E.pair a Y R j).readTickets p₀.x p₀.y p₀.route z x y hi *
              GeneralLinearGroup.map (PadicInt.toZModPow i) (a.input q.x v (D.1.dock ev)))

omit [Algebra.IsAlgebraic ℚ k] in
/-- The changes from the prescribed source and to the prescribed target are
fixed before specifying the level, the two tickets or a reference path. -/
theorem prescribed_return (p₀ : EmbeddingReturn (R.line extra).cage.W)
    (q : EmbeddingReturn D.1) (hφ : q.φ = p₀.φ)
    (hx : D.1.eval q.x = ((R.line extra).cage.W.eval p₀.x).comp
      ((R.line extra).cage.baseHom.ψ.comp (R.base extra).ψ)) :
    E.ReadsReturn a Y R p₀ q := by
  obtain ⟨ev, ew, hr⟩ := DeskProjection.embedding_return (R.line extra).cage
    ((E.marked a).toDesk Y R) ((E.marked a).toDesk_base Y R) p₀ q hφ hx
  exact ⟨ev, ew, fun hi z x y => E.prescribed a Y R hi p₀.x p₀.y p₀.route z x y
    q.x q.y ev ew q.route hr⟩

/-- The desk reading and both evaluations of the very same line return.
The point equations are the inputs for `SeedLine.ordinary_ticket`. -/
def ReadsGraph (x y : r.P.Cover B.ring →+* ℂ) (j : Routes.Vertex Unit Empty 0)
    (φ : ℂ →+* ℂ) (m n : D.1.Mark) : Prop :=
    let L := R.line extra
    ∃ (via : φ.comp (D.1.eval m) = D.1.eval n) (p₀ : EmbeddingReturn L.cage.W),
      p₀.φ = φ ∧ E.ReadsReturn a Y R p₀ ⟨m, n, φ, via⟩ ∧
      (∀ z : L.M.D.R, L.cage.W.loc p₀.x (algebraMap L.M.D.R L.M.line.B z) =
        x (L.coverBase z)) ∧
      L.cage.W.loc p₀.x L.M.line.w = x (L.coverBase (L.M.centre j)) ∧
      (∀ z : L.M.D.R, L.cage.W.loc p₀.y (algebraMap L.M.D.R L.M.line.B z) =
        y (L.coverBase z)) ∧
      L.cage.W.loc p₀.y L.M.line.w = y (L.coverBase (L.M.centre j))

omit [Algebra.IsAlgebraic ℚ k] in
set_option maxHeartbeats 400000 in
/-- Start with the horizontal component of the common translated cover.
The chart return uses only the common base of this component. Both
endpoint equations for evaluating the ordinary tickets hold at the
very marks used to recover the desk matrix. -/
theorem from_graph {i : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim)}
    (hr : (S.addHorizontal H).Translated H.emb i r)
    (j : Routes.Vertex Unit Empty 0)
    (x y : r.P.Cover B.ring →+* ℂ) (u v : B.Fibre)
    (hx : x.comp (R.line extra).coverBase =
      (R.line extra).M.D.point (H.emb.comp u.toRingHom))
    (hy : y.comp (R.line extra).coverBase =
      (R.line extra).M.D.point (H.emb.comp v.toRingHom))
    (φ : ℂ →+* ℂ)
    (hφ : φ.comp (x.comp (R.line extra).coverBase) =
      y.comp (R.line extra).coverBase)
    (m n : D.1.Mark) (δ : D.1.A →+* B.ring) (hd : H.spec.comp E.ψ = δ)
    (hm : D.1.eval m = H.emb.comp (u.toRingHom.comp δ))
    (hn : D.1.eval n = H.emb.comp (v.toRingHom.comp δ)) :
    E.ReadsGraph a Y R x y j φ m n := by
  subst δ
  unfold ReadsGraph
  intro L
  have ho : L.M.centre j ∉ L.M.line.holes := (E.marked a).ordinary Y R hr j
  have clear : SheetAlgebras.ClearOver L.M.line (L.M.centre j) L.coverBase :=
    L.seedClear (R.frames extra) 0 j
  have hbase : L.M.D.incl.comp (R.base extra).ψ = E.ψ := R.base_eq extra
  have marks := L.graph_return (D₀ := D.1) j (R.base extra) E.ψ hbase ho clear
    x y u v hx hy φ hφ m n hm hn
  obtain ⟨via, p₀, hp, hs, rest⟩ := marks
  have eq := E.prescribed_return a Y R p₀ ⟨m, n, φ, via⟩ hp.symm hs
  exact ⟨via, p₀, hp, eq, rest⟩

local notation "N₁" => r.P.Cover B.ring

set_option maxHeartbeats 400000 in
/-- The reading for all lifts and rebases at the specified change of place. -/
def ReadsOrigin (g : k ≃+* k) (φ : ℂ ≃+* ℂ) : Prop :=
  let chart := (r.P.fromSpread B.ring).comp (R.line extra).M.A.incl
  let base₀ := (R.line extra).coverBase
  ∀ (u v : Sol r.P.zeroPoint N₁)
    (_ : g.toRingHom.comp (u.toRingHom.comp base₀) = v.toRingHom.comp base₀)
    (s₁ s₂ : N₁ →+* N₁), s₁.comp chart = chart → s₂.comp chart = chart →
    ∀ (j : Routes.Vertex Unit Empty 0) (m n : D.1.Mark) (δ : D.1.A →+* B.ring),
      H.spec.comp E.ψ = δ →
      D.1.eval m = H.emb.comp ((r.P.fibreEquiv B.ring u).toRingHom.comp δ) →
      D.1.eval n = H.emb.comp ((r.P.fibreEquiv B.ring v).toRingHom.comp δ) →
      E.ReadsGraph a Y R (H.emb.comp (u.toRingHom.comp s₁))
        ((H.emb.comp g.toRingHom).comp (u.toRingHom.comp s₂)) j φ.toRingHom m n

omit [Algebra.IsAlgebraic ℚ k] in
set_option maxHeartbeats 400000 in
/-- Use an embedding chosen before the desk system. Its restriction to
the algebraic field is the only property needed at any of the lifts. -/
theorem of_conjugation {i : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim)}
    (hr : (S.addHorizontal H).Translated H.emb i r) (g : k ≃+* k)
    (φ : ℂ ≃+* ℂ) (hφ : φ.toRingHom.comp H.emb = H.emb.comp g.toRingHom) :
    E.ReadsOrigin a Y R g φ := by
  unfold ReadsOrigin
  intro chart base₀ u v h s₁ s₂ h₁ h₂ j m n δ hd hm hn
  have fixed (s : N₁ →+* N₁) (hs : s.comp chart = chart) : s.comp base₀ = base₀ :=
    RingHom.ext fun z => RingHom.congr_fun hs ((R.line extra).M.D.ev z)
  have hf := fixed s₁ h₁
  have ht := fixed s₂ h₂
  refine E.from_graph a Y R hr j _ _ (r.P.fibreEquiv B.ring u)
    (r.P.fibreEquiv B.ring v) ?_ ?_ φ.toRingHom ?_ m n δ hd hm hn
  · exact RingHom.ext fun z => congrArg (fun w => H.emb (u w)) (RingHom.congr_fun hf z)
  · exact RingHom.ext fun z => congrArg H.emb
      ((congrArg (fun w => g (u w)) (RingHom.congr_fun ht z)).trans (RingHom.congr_fun h z))
  · exact RingHom.ext fun z => (RingHom.congr_fun hφ (u (s₁ (base₀ z)))).trans
      (congrArg (fun w => H.emb (g (u w))) ((RingHom.congr_fun hf z).trans
        (RingHom.congr_fun ht z).symm))

set_option maxHeartbeats 400000 in
/-- At the origin choose the embedding once, before the lifts and rebases.
The two readings are of the same algebraic point at the two places.
The target desk lift need only give the conjugate values on the moving
base. In particular it can be the source lift when these values are fixed. -/
theorem from_origin {i : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim)}
    (hr : (S.addHorizontal H).Translated H.emb i r) (g : k ≃+* k) :
    ∃ φ : ℂ ≃+* ℂ, φ.toRingHom.comp H.emb = H.emb.comp g.toRingHom ∧
      E.ReadsOrigin a Y R g φ := by
  obtain ⟨φ, hφ, _⟩ := LiftPairing.paired_root_returns H.emb (H.emb.comp g.toRingHom)
  exact ⟨φ, hφ, E.of_conjugation a Y R hr g φ hφ⟩

end Horizontal.Placement
end
end SectionConjecture.LogBound.TorusSelection.Coverage
