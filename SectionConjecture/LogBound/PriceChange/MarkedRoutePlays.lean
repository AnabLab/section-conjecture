import SectionConjecture.LogBound.PriceChange.PhysicalEndpoints
import SectionConjecture.LogBound.PriceChange.ShutterPlays

/-!
# Both marked endpoint comparisons on the same scalar plays

Trcal 449–475 and trwindow 316–352. Index the two walks by side, then
the two markings of each walk by arc. The ordinary endpoint is vertex
two of the extended path, and the split origin is the common last vertex.
Choose the representatives and plays before the daily logarithms.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange

noncomputable section

open Filter OAI.NumberTheory.Transcendence
open Schanuel Presentation Circuit CAT MovingFlags Growth
open PeriodBounds HodgeBounds HodgeBounds.DiagramBounds RecoveryOrders Matrix
open ShiftedLattice Leakage
open PadicSchanuel Polylogarithm Polylogarithm.Shape FourierFrames
open ScalarSteps PriceBounds InitialMotions Coding.SmallColumns
open HodgeBounds.DiagramBounds Construction BoundaryCosts ProductDisks
open OAI.AlgebraicGeometry.ZilberPink.Grid
open scoped Alphabet Topology

attribute [local instance] binaryDigit registerAlphabet

variable {s : Shape} {n : ℕ} {order : Fin n ≃ s.Q}
  [Schanuel.StateSpace.Facts] {ι : Type} {B : ScaledFamily ι}
  {K S : LogScale B.U} {N R : ℕ} {η : ℝ} {F : Measurement B K S N R η}
  {E : ℕ} {ε M J : ℝ} {c : ι → Option Bool → s.Code}
  {j q : s.Q} {u : ι → Option Bool → s.Q → ℂ} {i : ι} {d : s.Q → ℂ}

/-- Both reference errors for each walk hold at the chosen sample on
the very vertices that pay the two scalar products. -/
theorem eventually_marked_route_plays [OriginalSpaceLaws]
    (fit : MatrixModels.Fits B K N R) {budget : ℝ} (hb : 0 < budget)
    (X : ι → Bool → s.Lifts ℂ)
    (split : (calendarFlag (s := s) F E 0 0).Represents (scalarOrigin s F E))
    (endpoints : ∀ b,
      let read := calendarFlag F E (fun a => c a (shutterTarget b))
        (fun a => u a (shutterTarget b))
      let final := scalarModel (s := s) F E (fun a => u a (shutterTarget b)) (fun a => X a b)
      read = calendarPoint final ∧ read.Represents final)
    (e : Bool → Bool → Bool → ∀ i, GL s.Wire (Bits (screen K R i)))
    {y : Bool → Bool → Bool → StateFamily B (fun i => ComplexDigits (screen K R i) s.Wire)}
    (hy : ∀ b arc t, (y b arc t).Represents
      (LimitState.relabel (fun i => ComplexDigits.dual (e b arc t i))
        (legEnds (scalarOrigin s F E)
          (scalarModel (s := s) F E (fun a => u a (shutterTarget b)) (fun a => X a b)) t))) :
    ∀ᶠ i in B.U, ∀ {d : s.Q → ℂ},
    MeasuredRoute order F E ε M c j q u i d →
    ∀ (g : GateScale (K.height i)) [g.fuel.Policy] [Fact (FlagTests.FlagTemplateLaws g.fuel.C)]
      [(binaryArena (B.arena i)).Fold] (p : g.fuel.SynchronizedShift (binaryArena (B.arena i))),
    0 ≤ J → 1 + J ≤ M →
    let final := fun b => scalarModel (s := s) F E (fun a => u a (shutterTarget b))
      (fun a => X a b)
    let read := fun t => calendarFlag F E (fun a => c a t) (fun a => u a t) i
    let w := Fin.cons (α := fun _ => s.Code) (c i none) (fun _ : Fin n => 0)
    let axes := Fin.cons (α := fun _ => s.Q) j order
    let δ := ε / ((n + 3 : ℕ) : ℝ)
    ∃ x : Fin (n + 4) → (B.arena i).S (ComplexDigits (screen K R i) s.Wire),
      x 0 = calendarPoint (final true) i ∧ x 1 = read (some false) ∧
      x 2 = calendarPoint (final false) i ∧
      x (Fin.last (n + 3)) = calendarFlag (s := s) F E 0 0 i ∧
      (∀ a, Arena.Caps (A := binaryArena (B.arena i)) 0 1 (x a)) ∧
      (∀ b arc, let turn := fun t => ComplexDigits.dual (e b arc t i)
        (∀ t u v, turn t (u + v) = turn t u + turn t v) ∧
        (dist (y b arc false i) (run (turn false) (x (Fin.last (n + 3)))) +
          dist (run (turn true) (x (if b then 0 else 2))) (y b arc true i)) /
            (ScaleCap.width * √(Real.log (K.height i))) < budget) ∧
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
  let read := fun b => calendarFlag F E (fun a => c a (shutterTarget b))
    (fun a => u a (shutterTarget b))
  have event (b : Bool) := eventually_marked_endpoint_room (s := s) fit hb
    (x := legEnds (calendarFlag (s := s) F E 0 0) (read b))
    (a := legEnds (scalarOrigin s F E)
      (scalarModel (s := s) F E (fun a => u a (shutterTarget b)) (fun a => X a b)))
    (fun t => by cases t; exact split; exact (endpoints b).2) (e b) (hy b)
  filter_upwards [eventually_all.mpr event] with i hi d route g pol tests fold p hJ hM
  intro final r w axes δ
  obtain ⟨x, last, mid, first, origin, cap, plays⟩ := route.on_shift g p hJ hM
  have eq (b : Bool) : x (if b then 0 else 2) = read b i := by
    cases b
    · exact first
    · exact last
  refine ⟨x, last.trans (congrFun (endpoints true).1 i), mid,
    first.trans (congrFun (endpoints false).1 i), origin, cap, ?_, plays⟩
  intro b arc turn
  rw [origin, eq b]
  exact hi b arc

end
end SectionConjecture.LogBound.PriceChange
