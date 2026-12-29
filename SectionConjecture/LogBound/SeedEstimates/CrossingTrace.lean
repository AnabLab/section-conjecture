import SectionConjecture.LogBound.SeedEstimates.FrameVisits

/-!
# The affine path of a crossing

Trmark 194–212. Compare in the ordered hall, where both the
displacement in the issued coordinates and the path lifted from
the desk can be read, even for different chart presentations.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.RootedSweep.FrameCover

open OAI.AlgebraicGeometry.ZilberPink Tangent Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Groups
open ArchSlice GeneratingLine MarkedCharts HodgeBounds
open HodgeBounds.FourierGates VolumeComparison
open Transport.PeriodCalibration Puiseux DiagramBounds
open scoped Grid Alphabet

local instance traceDigit : Digit := ⟨2, Nat.prime_two⟩

variable [Current] {I : Type} [Fintype I] [DecidableEq I] {N bound : ℕ}
    {F : FrameCover I N bound}
    {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ} {K : Region}
    {w : ArchSlice.Wire ⟨FI.of I, K⟩ ℓ σ} {a : TablePoint F.G w} {wet : w.Wet}
    {k : ℝ} {fuel : ThermalData k} {temp : Therm} {W : GridW fuel temp}
    {D : ℝ} {diag : Spin → Smooth I}

/-- Keep the terminal arcs and the entire affine segment in the
ordered hall when extracting a crossing from the visit bounds. -/
def Crossing.Follows (x : Crossing a wet W D diag)
    (α : ∀ i, Arc (F.O.B i)) (b e : F.J.A →+* ℂ)
    (line : unitInterval → F.J.A →+* ℂ) : Prop :=
  x.atEnd.α = α ∧ (x.move.q x.move.z₀).comp x.atEnd.ev = b ∧
    x.atEnd.χ.comp x.atEnd.ev = e ∧
    ∀ t : unitInterval, (x.move.q ((1 - (t : ℝ)) • x.move.z₀ + (t : ℝ) • x.move.z₁)).comp x.atEnd.ev = line t

end SectionConjecture.LogBound.SeedEstimates.RootedSweep.FrameCover
