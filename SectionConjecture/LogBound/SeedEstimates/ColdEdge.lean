import SectionConjecture.LogBound.SeedEstimates.ChartSquare
import SectionConjecture.LogBound.SeedEstimates.ColdTurns

/-!
# Issued numerator of the adapted cold vertex

Trmark 340–378. Keep the recursive frame on the child and use
the marked adjusted columns themselves at the final image. The map
on the bands is fixed before the return and the length are known.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Matrix Transport Motion Grid DigitWindows

attribute [local instance] Clarity.holds

private theorem to_display {A P : Type} [CommRing A] {φ : P → A →+* ℂ} {i j : FI}
    {U : P → PointComparison i} {V : P → PointComparison j} {f : Arrow A i j}
    (hf : f.agrees φ U V) (g : GL i.α ℚ) (q : P) (n : ℤ)
    {x : GL i.α ℤ_[2]} {y : GL j.α ℤ_[2]}
    (hx : liftTurn x = Motion.read (Motion.frame g) ((U q).move n))
    (hy : (V q).move n = liftTurn y) (L : Region) :
    let C := copZ L (f.framed g 1).cleared.val
    C.comp (copP L x.val) = (copP L y.val).comp C := by
  refine Arrow.band_turn (U := U) (V := V) (f := f) g 1 q n hx ?_ hf L
  rw [hy]
  simp [Motion.frame, Motion.read]

namespace DisplayColumns

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
    {d₀ E : Subtype P} {N : Generators d₀} {B : Tests N}
    {s : LivePlan (admissible d₀ B.selection) E} {h d R : ℕ}
    {F : ModuleFlag K (PeriodFlags.Ix h d R)} {Y : Panel 2 E.1 (PeriodFlags.Ix h d R)}
    {p : CentralPlan (admissible d₀ B.selection) E Y F s} (a : DisplayColumns p)

/-- A single integer arrow, from the last recursive basis to the displayed one. -/
def coldEdge : Arrow E.1.A s.root.n a.W :=
  a.cold.arrow.framed (s.plan.basis (fun _ => 1)) 1

set_option maxHeartbeats 400000 in
/-- The lift at the actual mark is the output action on every finite band.
The child supplies its original integral moves, also at turn zero. -/
theorem coldEdge_turns (u q : EmbeddingReturn E.1) (same : u.y = q.y) :
    ∃ x, s.plan.IntegralTurns (fun _ => 1) (atLanding u) q x ∧
      ∀ (i : ℤ) (L : Region),
      let C := copZ L a.coldEdge.cleared.val
      C.comp (copP L (x i).val) =
        (copP L (a.a.markedMatrix a.b q.x q.y q.route).val).comp C := by
  obtain ⟨x, hx⟩ := s.integral_landing (B := B) u q same
  refine ⟨x, hx, fun i L => ?_⟩
  exact to_display (i := s.root.n) (j := a.W) (U := s.root.shot)
    (V := fun z => z.shot a.cold.target) (f := a.cold.arrow) a.cold.agrees
    (s.plan.basis (fun _ => 1)) q i (x := x i) (y := a.a.markedMatrix a.b q.x q.y q.route)
    ((hx.shows (fun _ => 1) i).1) (a.cold_move q i) L

end DisplayColumns
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
