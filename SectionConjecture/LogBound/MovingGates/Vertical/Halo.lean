import OAI.AlgebraicGeometry.ZilberPink.Transport.Continuation.GridTests
import OAI.NumberTheory.Transcendence.VolumeComparison.Concentration.Angle

/-!
# The quotient of the rooted sampling circle
-/

namespace SectionConjecture.LogBound.MovingGates.Vertical

noncomputable section

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink.Transport
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds VolumeComparison
open Exterior MeasureTheory
open scoped OAI.Analysis.Harmonic

/-- The inverse-disk boundary angle is the inverse of the powered root angle.
Like the quotient in `Transit.halo`, it preserves Haar measure. This is the circle
used at fixed horizontal displacement in trcal 289–312 and [M] 8121–8227. -/
def rootHalo (e : ℕ+) : CircleQuotient where
  turn θ := (θ ^ e.val)⁻¹
  measure := (Measure.measurePreserving_inv _).comp (circle_pow e)
  quotient := by
    have hc : Continuous (fun θ : Circle => (θ ^ e.val)⁻¹) := by fun_prop
    refine hc.isClosedMap.isQuotientMap hc (fun θ => ⟨phaseRoot e θ⁻¹, ?_⟩)
    dsimp only
    rw [phaseRoot_pow, inv_inv]

/-- The angular map used by the powered root quotient. -/
theorem rootHalo_turn (e : ℕ+) (θ : Circle) : (rootHalo e).turn θ = (θ ^ e.val)⁻¹ := rfl

/-- The point on the fixed horizontal circle for the annular comparison. -/
def horizontal (S : Bool → ℝ) (x : Circle) : ℂ := FourierGates.rim (S true) x

/-- The rooted cusp point before projection to the line coordinate. -/
def vertical (e : ℕ+) (S : Bool → ℝ) (θ : Circle) : ℂ :=
  FourierGates.rim (S false / (e.val : ℝ)) θ

/-- Taking a vertical slice of the sampling point keeps the horizontal coordinate
fixed and varies the rooted cusp coordinate. This is the separation of angles in
trcal 289–312 and [M] 8121–8227. -/
theorem tint_eq_fuse (p : Adapter.Pool) (S : Bool → ℝ) (x θ : Circle) :
    p.tint S (DiagramBounds.pair x θ) =
      CompositeHeights.fuse (horizontal S x) (vertical p.e S θ) := by
  funext j
  cases j
  · rfl
  · change (Real.exp (-(S true / ((1 : ℕ) : ℝ))) : ℂ) * (x : ℂ) = horizontal S x
    rw [Nat.cast_one, div_one]
    rfl

/-- The rooted cusp coordinate projects to the unrooted sampling circle. Its
inverse-disk variable uses the angular quotient of trcal 289–312 and [M] 8121–8227. -/
theorem vertical_pow (e : ℕ+) (S : Bool → ℝ) (θ : Circle) :
    (vertical e S θ) ^ e.val = (Real.exp (-S false) : ℂ) / ((rootHalo e).turn θ : ℂ) := by
  have he : (e.val : ℝ) ≠ 0 := by exact_mod_cast e.pos.ne'
  rw [vertical, FourierGates.rim, mul_pow, ← Complex.ofReal_pow, ← Real.exp_nat_mul,
    ← neg_div, mul_div_cancel₀ _ he, rootHalo_turn, Circle.coe_inv, Circle.coe_pow,
    div_inv_eq_mul]

end

end SectionConjecture.LogBound.MovingGates.Vertical
