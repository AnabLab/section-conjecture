import SectionConjecture.LogBound.SeedEstimates.LandingTurns

/-!
# The expansion turn on the detector

Trmark 306–334 and 372–378. Project the arithmetic return through
the selected passes, and then through the nearby marking. The two
arms have the same endpoints here, before either the passive path
or the corrected ray. Retain the order of the original pair.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Transport Period

variable [Tangent.Current] {I : Type} [Fintype I] [DecidableEq I]

/-- This is the actual integral transport on the open variety. -/
theorem detector_zero (X : HodgeEstimate I) (h : X.V.toArithmeticSystem.Integral)
    (t : EmbeddingReturn X.B.D) :
    Motion.liftTurn (h.trZ _ _ (X.b.funnel.up t.x t.y t.route)) = (X.shot t).move 0 := by
  have e : (X.shot t).move 0 = (X.shot t).tr := by
    simp [PointComparison.move, PointComparison.flow]
  rw [Motion.liftTurn, h.up_trZ, e]
  rfl

omit [Tangent.Current] in
theorem original_zero {P : Type} {U : P → PointComparison I} {p q : P}
    {x : ℤ → GL I ℤ_[2]} (hx : Motion.Shows U 1 p q x) :
    Motion.liftTurn (x 0) = (U q).move 0 := by
  simpa only [Motion.frame, _root_.map_one, Motion.read, inv_one, one_mul, mul_one]
    using (hx 0).1

variable {K : IntermediateField ℚ ℂ} {D : Desk K → Prop} {d E : Subtype D}
    {N : Generators d} {B : Tests N} (r : PairRequest B E)

/-- The mark includes all refinements of the original detector. -/
abbrev PairRequest.projected (q : EmbeddingReturn E.1) :=
  let t := r.mark q
  r.Y.b.funnel.up t.x t.y t.route

/-- Identify the integral zero turn without choosing new lifts after
seeing the displaced point. The cast is the one used in the page. -/
theorem PairRequest.projected_zero (q : EmbeddingReturn E.1)
    (h : r.Y.V.toArithmeticSystem.Integral) (p : EmbeddingReturn E.1) :
    let P := h.trZ _ _ (r.projected q)
    ∀ x : ℤ → GL r.input.n.α ℤ_[2], Motion.Shows r.input.shot 1 p q x →
      x 0 = r.frame_eq ▸ glTens (P, glDual P) := by
  let P := h.trZ _ _ (r.projected q)
  suffices ∀ (e : r.frame = r.input.n) (x : ℤ → GL r.input.n.α ℤ_[2]),
      Motion.Shows r.input.shot 1 p q x → x 0 = e ▸ glTens (P, glDual P) from this r.frame_eq
  rw [r.input_eq]
  intro e x hx
  change x 0 = glTens (P, glDual P)
  apply ArithmeticSystem.Integral.up_injective
  have hp : Motion.liftTurn P = (r.Y.shot (r.mark q)).move 0 := detector_zero r.Y h _
  refine (original_zero hx).trans ?_
  change ((r.Y.shot (r.mark q)).tensor (r.Y.shot (r.mark q)).dual).move 0 = _
  rw [PointComparison.move_tensor, PointComparison.move_dual, map_glTens, map_glDual, ← hp]

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
