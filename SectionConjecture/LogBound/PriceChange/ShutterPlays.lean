import SectionConjecture.LogBound.InitialMotions.ShutterLogs
import SectionConjecture.LogBound.PriceChange.CalendarShutter

/-!
# The two scalar schedules on the same replica

Trwindow 316–351 and trcal 449–495. The charge for the shorter schedule
uses the same price per step. On any synchronized shift the ordinary
vertices have literally the same plays in both schedules. The daily
logarithms are supplied only for the deep, working and two shutter points.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange

noncomputable section

open Filter OAI.NumberTheory.Transcendence
open Schanuel Presentation Circuit CAT MovingFlags Growth
open PeriodBounds HodgeBounds HodgeBounds.DiagramBounds RecoveryOrders Matrix
open ShiftedLattice Leakage
open PadicSchanuel Polylogarithm Polylogarithm.Shape FourierFrames
open ScalarSteps PriceBounds InitialMotions
open scoped Alphabet Topology

attribute [local instance] binaryDigit registerAlphabet

variable {s : Shape} {n : ℕ} {order : Fin n ≃ s.Q}
  [Schanuel.StateSpace.Facts] {ι : Type} {B : ScaledFamily ι}
  {K S : LogScale B.U} {N R : ℕ} {η : ℝ} {F : Measurement B K S N R η}
  {E : ℕ} {ε M J : ℝ} {c : ι → Option Bool → s.Code}
  {j q : s.Q} {u : ι → Option Bool → s.Q → ℂ} {i : ι} {d : s.Q → ℂ}

/-- One choice of capped representatives and plays works for all drifts
through the four prescribed vertices. For each drift and tower of orders
the ordinary and extended estimates hold on the same replicas. -/
theorem MeasuredRoute.on_shift [OriginalSpaceLaws]
    (route : MeasuredRoute order F E ε M c j q u i d)
    (g : GateScale (K.height i)) [g.fuel.Policy] [Fact (FlagTests.FlagTemplateLaws g.fuel.C)]
    [(binaryArena (B.arena i)).Fold] (p : g.fuel.SynchronizedShift (binaryArena (B.arena i)))
    (hJ : 0 ≤ J) (hM : 1 + J ≤ M) :
    let read := fun t => calendarFlag F E (fun a => c a t) (fun a => u a t) i
    let w := Fin.cons (α := fun _ => s.Code) (c i none) (fun _ : Fin n => 0)
    let axes := Fin.cons (α := fun _ => s.Q) j order
    let δ := ε / ((n + 3 : ℕ) : ℝ)
    ∃ x : Fin (n + 4) → (B.arena i).S (ComplexDigits (screen K R i) s.Wire),
      x 0 = read (some true) ∧ x 1 = read (some false) ∧ x 2 = read none ∧
      x (Fin.last (n + 3)) = calendarFlag (s := s) F E 0 0 i ∧
      (∀ a, Arena.Caps (A := binaryArena (B.arena i)) 0 1 (x a)) ∧
      ∃ y : Fin (n + 4) → ∀ t : Visor.Window p, Dome g.fuel.C g.fuel.Bin
          (g.fuel.page t.n (ComplexDigits (screen K R i) s.Wire)),
        (∀ a, p.season.Plays (thaw p.G J (x a)) (y a)) ∧
        ∀ (z : ℕ → s.Q → ℂ) (v : ℕ → Option Bool → s.Q → ℂ),
        Tendsto z g.pod.W.thermalScale.U (𝓝 d) →
        (∀ t, Tendsto (fun a => v a t) g.pod.W.thermalScale.U (𝓝 (u i t))) →
        (∀ᶠ a in g.pod.W.thermalScale.U, EqOutside j (z a) (v a none) ∧
          EqOutside q (v a none) (v a (some false)) ∧
          EqOutside q (v a (some false)) (v a (some true))) →
        ∀ {P : ℕ} (orders : SharedOrders (K.height i) P) (μ : AbsoluteValue ℂ ℝ),
        (∀ z, μ z = ‖z‖) →
        ∀ᶠ t : Visor.Window p in p.season.L,
          ScalarPathPayment g (δ * ((n + 1 : ℕ) : ℝ)) w axes ComplexDigits.dual
            (fun l a => walkLog order (z a) (v a none) l) orders μ t.n
            (fun l => y l.succ.succ t) ∧
          ScalarPathPayment (n := n + 2) g ε
            (Fin.cons (c i (some true)) (Fin.cons (c i (some false)) w))
            (shutterAxes order j q) ComplexDigits.dual
            (fun l a => shutterLog order (z a) (v a) l) orders μ t.n (fun l => y l t) := by
  intro read w axes δ
  obtain ⟨x, ht, hs, cap, bound, short, long⟩ := route
  let X := ComplexDigits (screen K R i) s.Wire
  let r : Fin (n + 4) → (B.arena i).S X :=
    Fin.cons (read (some true)) (Fin.cons (read (some false)) x)
  let y (a : Fin (n + 4)) (t : Visor.Window p) := t.act (thaw p.G J (r a))
  have hy (a) : p.season.Plays (thaw p.G J (r a)) (y a) := p.season.plays_act _
  refine ⟨r, rfl, rfl, ht, hs, ?_, y, hy, ?_⟩
  · intro l
    cases l using Fin.cases with
    | zero => exact bound (some true)
    | succ l =>
      cases l using Fin.cases with
      | zero => exact bound (some false)
      | succ l => exact cap l
  intro z v hz hv fixed P orders μ hμ
  have one := short g p hJ hM (fun l a => walkLog order (z a) (v a none) l)
    (walk_tendsto order hz (hv none))
    (fun l => fixed.mono fun a h => walk_fixed order (z a) (v a none) j h.1 l)
    (fun l => y l.succ.succ) (fun l => hy l.succ.succ) orders μ hμ
  have two := long g p hJ hM (fun l a => shutterLog order (z a) (v a) l)
    (shutter_tendsto order hz hv)
    (fun l => fixed.mono fun _ h => shutter_fixed order h.1 h.2.1 h.2.2 l)
    y hy orders μ hμ
  exact one.and two

end
end SectionConjecture.LogBound.PriceChange
