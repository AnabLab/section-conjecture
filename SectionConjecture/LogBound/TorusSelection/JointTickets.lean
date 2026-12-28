import SectionConjecture.LogBound.SeedEstimates.PreparedColumns
import SectionConjecture.LogBound.TorusSelection.JointDesks
import SectionConjecture.LogBound.TraceCharts.IssuedTickets
import SectionConjecture.LogBound.SeedEstimates.ContinuedTickets

/-!
# Read both horizontal tickets on one realized seed graph

Trmark 189–211 and 372–379. Use the ordinary vertex of the selected
factor in the full graph. The projected realization gives the return
and the two endpoint corrections, and the full graph gives the tickets.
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

namespace Horizontal

namespace Placement
variable [Tangent.Current] {K₀ : IntermediateField ℚ ℂ} {P : MarkedSystems.Desk K₀ → Prop}
    {ok : Inputs P} {D : Subtype P} {s : LivePlan ok D} {h d r₀ : ℕ}
    {Z : Panel 2 D.1 (PeriodFlags.Ix h d r₀)} {F : ModuleFlag K₀ (PeriodFlags.Ix h d r₀)}
    {plan : CentralPlan ok D Z F s} (a : plan.ArithmeticMarking)
    {H : Horizontal B} (E : H.Placement D.1)

variable {S : SeedInput B ε} (Y : SeedSystems S H.emb)
    {r : (S.addHorizontal H).joint.OnCover l.sectionAtZero (fun g : e.Y => g.val) H.emb}
    (R : ((E.marked a).adjoin Y).Realization r)

private abbrev indexedDeskSlot (S : SeedInput B ε) (H : Horizontal B) :
    (S.addHorizontal H).Seed := none

local notation "extra" => indexedDeskSlot S H
local instance indexedDeskRing : CommRing ((S.addHorizontal H).T extra) := H.ring
local instance indexedDeskDomain : IsDomain ((S.addHorizontal H).T extra) := H.domain

omit [Algebra.IsAlgebraic ℚ k] in
set_option maxHeartbeats 400000 in
/-- At the depth paid for the two denominators, the corrected reading
using the common evaluation determines the action on the adjusted lattice.
The two docks are fixed independently of the level and of both tickets. -/
theorem read_level (p₀ : EmbeddingReturn (R.line extra).cage.W)
    (q : EmbeddingReturn D.1) (ok₀ : E.ReadsReturn a Y R p₀ q)
    {J : Type} [Fintype J] [DecidableEq J] {m n : ℕ}
    (basis : Module.Basis J ℤ (a.adjusted m n)) (hm : 0 < m) (hn : 0 < n) :
    let π := DeskProjection.projection (R.line extra).cage
    let ρ := ((E.marked a).toDesk Y R).comp (R.line extra).cage.gate
    let v := ρ.lift (π.lift p₀.x)
    let w := ρ.lift (π.lift p₀.y)
    let W := (R.line extra).cage.W
    ∃ (ev : D.1.loc q.x = D.1.loc v) (ew : D.1.loc w = D.1.loc q.y),
      ∀ {j len : ℕ} (hj : len + (↑(m * n) : ℤ_[2]).valuation ≤ j)
        (_z : Line (W.loc W.zero).toRingHom (W.loc p₀.y).toRingHom)
        (x : (R.lines.line extra).cage.W.Fiber p₀.x ((R.frames extra).level j))
        (y : (R.lines.line extra).cage.W.Fiber p₀.y ((R.frames extra).level j))
        {t : W.A →+* ℂ} (c : Line (W.loc p₀.y).toRingHom t)
        (q₁ : Line (W.loc W.zero).toRingHom t),
        let red := GeneralLinearGroup.map (n := s.root.n.α) (PadicInt.toZModPow
          (len + (↑(m * n) : ℤ_[2]).valuation))
        let value := red (a.input w q.y (D.1.dock ew)) *
          ((E.pair a Y R j).continued p₀.x p₀.y p₀.route x y c q₁ hj *
            red (a.input q.x v (D.1.dock ev)))
        red (a.input q.x q.y q.route) = value ∧
          ∀ path, red (a.input q.x q.y path) = value →
            GeneralLinearGroup.map (PadicInt.toZModPow len)
                (a.markedMatrix basis q.x q.y q.route) =
              GeneralLinearGroup.map (PadicInt.toZModPow len)
                (a.markedMatrix basis q.x q.y path) := by
  intro π ρ v w W
  obtain ⟨ev, ew, readings⟩ := ok₀
  refine ⟨ev, ew, ?_⟩
  intro j len hj z x y t c q₁ red value
  have heq := readings hj z x y
  rw [← (E.pair a Y R j).continued_eq p₀.x p₀.y p₀.route z x y c q₁ hj] at heq
  exact ⟨heq, fun path eq => a.markedMatrix_level basis hm hn q.x q.y q.route path len
    (heq.trans eq.symm)⟩

end Placement

namespace Sources

variable [Tangent.Current] {K₀ : IntermediateField ℚ ℂ} {P : MarkedSystems.Desk K₀ → Prop}
    {ok : Inputs P} {D : Subtype P} {ι : Type} [Finite ι]
    (A : Sources ok D ι) {H : Horizontal B} (E : H.Placement D.1)
    {S : SeedInput B ε} (Y : SeedSystems S H.emb)
    {r : (S.withDesks H ι).joint.OnCover l.sectionAtZero (fun g : e.Y => g.val) H.emb}
    (R : (A.systems E Y).Realization r)

/-- Use the arithmetic markings already chosen in the presentations of
the columns. Thus the basis and the two denominators used in the level
budget belong to the very marking supplied to `Placement.read_level`. -/
def ofColumns {h d r₀ : ι → ℕ} {s : ι → LivePlan ok D}
    {Z : ∀ t, Panel 2 D.1 (PeriodFlags.Ix (h t) (d t) (r₀ t))}
    {F : ∀ t, ModuleFlag K₀ (PeriodFlags.Ix (h t) (d t) (r₀ t))}
    {plan : ∀ t, CentralPlan ok D (Z t) (F t) (s t)}
    (cols : ∀ t, DisplayColumns (plan t)) : Sources ok D ι :=
  ⟨h, d, r₀, s, Z, F, plan, fun t => (cols t).a⟩

private abbrev slot (S : SeedInput B ε) (H : Horizontal B) (t : ι) :
    (S.withDesks H ι).Seed := Sum.inl t

private abbrev vertices (I : SeedInput B ε) (i : I.Seed) :=
  Routes.Vertex (I.E i) (I.A i) (I.depth i)

local notation "I₀" => S.withDesks H ι
local notation "N₁" => r.P.Cover B.ring

omit [Algebra.IsAlgebraic ℚ k] in
set_option maxHeartbeats 400000 in
/-- Take the tickets from the same two joint markings as the registered
vertex readings. The joint orders and the levels may vary by packet. -/
theorem reading [Fintype (I₀).Seed] [DecidableEq (I₀).Seed]
    [∀ i, Fintype (vertices I₀ i)] [∀ i, DecidableEq (vertices I₀ i)]
    {n : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim)}
    (hr : (I₀).Translated H.emb n r) {g : k ≃+* k} {marks : B.Fibre → D.1.Mark}
    {φ : ℂ ≃+* ℂ} (h : A.Reads E Y R g marks φ) (t : ι)
    (u : Sol r.P.zeroPoint N₁) (s₁ s₂ : N₁ →+* N₁)
    (levels : (I₀).Seed → ℕ) (order : ℕ+)
    (he : ∀ i, Nat.card (GL (R.frames i).I (ZMod (2 ^ levels i))) ∣ order.val) :
    let chart := (r.P.fromSpread B.ring).comp (R.lines.line (slot S H t)).M.A.incl
    s₁.comp chart = chart → s₂.comp chart = chart →
    let m₀ := marks (r.P.fibreEquiv B.ring u)
    ∃ (via : φ.toRingHom.comp (D.1.eval m₀) = D.1.eval m₀)
      (p₀ : EmbeddingReturn (R.lines.line (slot S H t)).cage.W),
      p₀.φ = φ.toRingHom ∧
      E.ReadsReturn (A.a t) Y (A.atSource E Y R t) p₀ ⟨m₀, m₀, φ.toRingHom, via⟩ ∧
      SeedLines.AtOrder.Available R.lines R.frames levels order he
        ⟨slot S H t, Sum.inl ()⟩
        (H.emb.comp (u.toRingHom.comp s₁))
        ((H.emb.comp g.toRingHom).comp (u.toRingHom.comp s₂)) p₀ := by
  intro chart h₁ h₂ m₀
  obtain ⟨via, p₀, hp, read, hx, hwx, hy, hwy⟩ := h t u s₁ s₂ h₁ h₂
  have ho := (E.marked (A.a t)).ordinary Y (A.atSource E Y R t)
    (SeedInput.focus_translated t hr) (Sum.inl ())
  exact ⟨via, p₀, hp, read, SeedLines.AtOrder.available R.lines R.frames levels order he
    ⟨slot S H t, Sum.inl ()⟩ _ _ p₀ ho hx hwx hy hwy⟩

end Sources
end Horizontal
end
end SectionConjecture.LogBound.TorusSelection.Coverage
