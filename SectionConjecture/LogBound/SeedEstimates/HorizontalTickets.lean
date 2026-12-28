import SectionConjecture.LogBound.SeedEstimates.PulledReadout
import SectionConjecture.LogBound.MarkedCharts.DeskProjection
import SectionConjecture.LogBound.MarkedCharts.TicketRelative

/-!
# The last quotient on arbitrary horizontal tickets

Trmark 189–211, 372–379. The graph runs over the full set of frame
choices. The two reference frames are recovered by independent changes
at the ordered endpoints. Each change depends only on its own ticket,
before choosing the route or the chart in which to measure it.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags DigitWindows
open Nonstandard Grid ValuedLattice
open scoped Alphabet
open Matrix Transport JointPlan.Centres JointPlan.Centres.Restriction
open AlgebraicGeometry MarkedCharts LevelTorsors EtalePathAction FlagChanges

attribute [local instance] Clarity.holds

namespace CentralPlan.ArithmeticMarking

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
    {ok : Inputs P} {D : Subtype P} {s : LivePlan ok D} {h d R : ℕ}
    {X : Panel 2 D.1 (PeriodFlags.Ix h d R)} {F : ModuleFlag K (PeriodFlags.Ix h d R)}
    {p : CentralPlan ok D X F s} (a : p.ArithmeticMarking)
    {W : FI} {m n : ℕ}

variable {H : Hall} (f : Pass H D.1)

namespace Pair

variable {a f} {j : ℕ} (m₀ : a.Pair f j)

/-- Unique change from the integral frame at one mark to its ticket. -/
def changeAt (s₀ : H.Mark) (x : H.Fiber s₀ m₀.U) : GL s.root.n.α (ZMod (2 ^ j)) :=
  ((m₀.U.bijective_pushSol (m₀.input.tag.frame s₀)).surjective x).choose

theorem changeAt_spec (s₀ : H.Mark) (x : H.Fiber s₀ m₀.U) :
    m₀.U.pushSol (m₀.changeAt s₀ x) (m₀.input.tag.frame s₀) = x :=
  ((m₀.U.bijective_pushSol (m₀.input.tag.frame s₀)).surjective x).choose_spec

variable (v w : H.Mark) (r : H.Route (H.loc v) (H.loc w))
    (z : Line (H.loc H.zero).toRingHom (H.loc w).toRingHom)
    (x : H.Fiber v m₀.U) (y : H.Fiber w m₀.U) {k : ℕ}

/-- Read the ticket at the far end on the left. Undo both changes
in the reduced group, allowing a ticket at a higher level. -/
def readTickets (hk : k ≤ j) : GL s.root.n.α (ZMod (2 ^ k)) :=
  (LevelTorsors.reduce hk (m₀.changeAt w y))⁻¹ *
      ((LevelTorsors.reduce hk (m₀.input.matrix z y))⁻¹ *
        LevelTorsors.reduce hk (m₀.input.matrix z (r.sol x))) *
    LevelTorsors.reduce hk (m₀.changeAt v x)

theorem readTickets_eq (hk : k ≤ j) :
    m₀.readTickets v w r z x y hk = m₀.original v w r z hk := by
  rw [m₀.original_eq, ← a.integral_pull]
  exact IsFrameTorsor.ticket_relative m₀.input r z hk x y _ _ (m₀.changeAt_spec v x) (m₀.changeAt_spec w y)


variable {J : Hall} (C : Cage J) {g : Pass C.W D.1} {d₀ : Hom J D.1}
    (T : a.Pair g j)

/-- Recover the source action over the base of the realized line from
two arbitrary tickets. The two projected marks and the projected route
all use the restriction of the same pass to the auxiliary section. -/
theorem on_desk (hg : g.toHom = d₀.comp C.baseHom)
    (u₀ u₁ : C.W.Mark) (q : C.W.Route (C.W.loc u₀) (C.W.loc u₁))
    (p₀ : Line (C.W.loc C.W.zero).toRingHom (C.W.loc u₁).toRingHom)
    (x₀ : C.W.Fiber u₀ T.U) (x₁ : C.W.Fiber u₁ T.U) (hk : k ≤ j) :
    let π := DeskProjection.projection C
    let d := g.comp C.gate
    T.readTickets u₀ u₁ q p₀ x₀ x₁ hk = GeneralLinearGroup.map (PadicInt.toZModPow k)
      (a.input (d.lift (π.lift u₀)) (d.lift (π.lift u₁))
        (d.sendLift (π.lift u₀) (π.lift u₁) (π.sendLift u₀ u₁ q))) := by
  rw [readTickets_eq, original_eq]
  exact congrArg (GeneralLinearGroup.map (PadicInt.toZModPow k))
    (DeskProjection.route C g hg a.input u₀ u₁ q)

/-- On the marked auxiliary section the ticket reading is the reduction
of the input transport on the original desk, with no projection left. -/
theorem on_gate (u₀ u₁ : J.Mark) (q : J.Route (J.loc u₀) (J.loc u₁))
    (p₀ : Line (C.W.loc C.W.zero).toRingHom (C.W.loc (C.gate.lift u₁)).toRingHom)
    (x₀ : C.W.Fiber (C.gate.lift u₀) T.U) (x₁ : C.W.Fiber (C.gate.lift u₁) T.U)
    (hk : k ≤ j) :
    let d := g.comp C.gate
    T.readTickets (C.gate.lift u₀) (C.gate.lift u₁) (C.gate.sendLift u₀ u₁ q) p₀ x₀ x₁ hk =
      GeneralLinearGroup.map (PadicInt.toZModPow k)
        (a.input (d.lift u₀) (d.lift u₁) (d.sendLift u₀ u₁ q)) := by
  intro d
  dsimp only [d]
  rw [readTickets_eq, original_eq, Pass.comp_sendLift]
  rfl
end Pair

variable {j : ℕ} {f}

/-- For the same two endpoint roots and Tate factor the arithmetic
matrix and last permutation are determined by the corrected ticket
reading. The two routes, charts and pairs of tickets may all differ. -/
theorem from_tickets (m₀ : a.Pair f j) (b : Module.Basis W.α ℤ (a.adjusted m n))
    (u : Restriction W h d R) (l t : u.Basis) (hm : 0 < m) (hn : 0 < n)
    (hu : u.U = (a.clear.equations.rangeRestrict.comp (a.adjusted m n).subtype).ker.map
      b.equivFun.toLinearMap)
    (hc : ∀ z : (a.clear.equations.rangeRestrict.comp (a.adjusted m n).subtype).ker,
      ∃ w : u.U, w.val = b.equivFun z.val ∧ (m : ℤ) • u.read w = a.clear.columns z.val.val)
    (v w : H.Mark) (r : H.Route (H.loc v) (H.loc w))
    (z : Line (H.loc H.zero).toRingHom (H.loc w).toRingHom)
    (x : H.Fiber v m₀.U) (y₀ : H.Fiber w m₀.U)
    (B : Region) (hj : B.len + (↑(m * n) : ℤ_[2]).valuation ≤ j)
    {S : PadicSchanuel.Polylogarithm.Shape} {y : S.Q → ℂˣ}
    (α β : TorusActions.Endpoint (2 ^ B.len) y) :
    let c := α.ratio β ^ S.D
    let e := fun q => bandMatrix B c (a.markedMatrix b (f.lift v) (f.lift w) (f.sendLift v w q))
    let g := fun q p' => m₀.active v w q p' B (le_trans (Nat.le_add_right ..) hj) c
    ∀ q z' (x' : H.Fiber v m₀.U) (y' : H.Fiber w m₀.U),
      m₀.readTickets v w r z x y₀ hj = m₀.readTickets v w q z' x' y' hj →
        e r = e q ∧ ∀ (Z : Type), Equiv.prodCongr (g r z).toEquiv (Equiv.refl Z) =
          Equiv.prodCongr (g q z').toEquiv (Equiv.refl Z) := by
  intro c e g q z' x' y' eq
  rw [Pair.readTickets_eq, Pair.readTickets_eq] at eq
  exact (a.read_quotient m₀ b u l t hm hn hu hc v w r z B hj α β).2 q z' eq

end CentralPlan.ArithmeticMarking
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
