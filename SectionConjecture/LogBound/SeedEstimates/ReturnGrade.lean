import SectionConjecture.LogBound.SeedEstimates.MovingGrades

/-!
# Moving the home of an issued grade to its lifted centre

For #2098, #3672 doubt 1, trwindow 92–116. Keep the target and both
evaluated directions. The change from the diagonal return to the supplied
one is on the right and is constant through the entire sampling circle.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.Displaced.Grade

open OAI.AlgebraicGeometry.ZilberPink Availability
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems
open Transport Matrix

variable [Tangent.Current] {n : Type} [Fintype n] [DecidableEq n] (g : Grade n)

/-- The two directions are already in the complex chart of the target. -/
def diagonal : Grade n :=
  {g with
    p := ⟨g.p.y, g.p.y, RingHom.id _, rfl⟩
    left := g.p.φ ∘ g.left
    right := g.p.φ ∘ g.right}

/-- At a common turn, two notes of one estimate differ by their transports
alone: the flow uses only the nilpotent of the estimate. -/
private lemma shot_move (X : HodgeEstimate n) (p q : EmbeddingReturn X.B.D) (j : ℤ) :
    ((X.shot p).move j)⁻¹ * (X.shot q).move j = ((X.shot p).tr)⁻¹ * (X.shot q).tr := by
  show ((X.shot p).flow (-j : ℚ_[2]) * (X.shot p).tr)⁻¹ *
      ((X.shot p).flow (-j : ℚ_[2]) * (X.shot q).tr) = _
  rw [_root_.mul_inv_rev, _root_.mul_assoc, _root_.inv_mul_cancel_left]

/-- The change from the diagonal pair to the given one is the same at
every sample. -/
private lemma diagonal_quotient (s₀ s : ℂ) (a₀ a : ℝ) :
    (g.diagonal.mark s a).m⁻¹ * (g.mark s a).m =
      (g.diagonal.mark s₀ a₀).m⁻¹ * (g.mark s₀ a₀).m := by
  have e (s : ℂ) (a : ℝ) : (g.diagonal.mark s a).m⁻¹ * (g.mark s a).m =
      glTens (((g.X.shot ⟨g.p.y, g.p.y, RingHom.id _, rfl⟩).tr)⁻¹ * (g.X.shot g.p).tr,
        glDual (((g.X.shot ⟨g.p.y, g.p.y, RingHom.id _, rfl⟩).tr)⁻¹ * (g.X.shot g.p).tr)) := by
    rw [← shot_move g.X _ g.p (g.turn s a), _root_.map_mul glDual, _root_.map_inv glDual,
      ← Prod.mk_mul_mk, ← Prod.inv_mk, _root_.map_mul glTens, _root_.map_inv glTens]
    rfl
  rw [e, e]

/-- A single integral change for the two arms together. Regularity at
one sample fixes d. The right side is definitionally
`ArchSlice.Wire.Letters.placed d (g.diagonal.mark s a)` at the consumer. -/
theorem diagonal_change {s₀ : ℂ} {a₀ : ℝ} (good : (g.mark s₀ a₀).Regular)
    (diag : (g.diagonal.mark s₀ a₀).Regular) :
    ∃ d : GL (n × n) ℤ_[2], ∀ (s : ℂ) (a : ℝ), (g.diagonal.mark s a).Regular →
      g.mark s a = {g.diagonal.mark s a with
        m := GeneralLinearGroup.map (algebraMap ℤ_[2] ℚ_[2]) ((g.diagonal.mark s a).moveZ * d)} := by
  refine ⟨(g.diagonal.mark s₀ a₀).moveZ⁻¹ * (g.mark s₀ a₀).moveZ, fun s a h => ?_⟩
  refine Smooth.ext rfl rfl ?_
  show (g.mark s a).m = GeneralLinearGroup.map (algebraMap ℤ_[2] ℚ_[2])
    ((g.diagonal.mark s a).moveZ * ((g.diagonal.mark s₀ a₀).moveZ⁻¹ * (g.mark s₀ a₀).moveZ))
  rw [_root_.map_mul, _root_.map_mul, _root_.map_inv, h.move, diag.move, good.move,
    ← diagonal_quotient g s₀ s a₀ a, _root_.mul_inv_cancel_left]

end SectionConjecture.LogBound.SeedEstimates.Displaced.Grade
