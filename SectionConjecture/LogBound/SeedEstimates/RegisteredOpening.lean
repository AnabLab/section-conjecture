import SectionConjecture.LogBound.SeedEstimates.CrossingTrace
import SectionConjecture.LogBound.SeedEstimates.CrossingReduction
import SectionConjecture.LogBound.SeedEstimates.OpeningTicket
import SectionConjecture.LogBound.SeedEstimates.RegisteredReading

/-!
# The direct grades at a registered landing

Trmark 194–212 and 370–395. Use the measured placement in the
paid row. Its reduction agrees with the direct grade in the frame
specified before measurement, on every argument of the grade.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.RootedSweep.FrameCover

open OAI.AlgebraicGeometry.ZilberPink Availability Tangent Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Groups Matrix
open ArchSlice GeneratingLine OrderedTuple CuspLine MarkedCharts HallFrames
open HodgeBounds HodgeBounds.FourierGates VolumeComparison
open Transport.PeriodCalibration Puiseux LocalSplitting RoomCap
open TraceCharts DiagramBounds CircleSeed.GeometricTree CircleSeed.GeometricTree.Ordinary
open CircleSeed.GeometricTree.Ordinary.SectionPorts ArchSlice.Wire HodgeState
open scoped Grid Alphabet

local instance registeredOpeningDigit : Digit := ⟨2, Nat.prime_two⟩

variable [Current] {I : Type} [Fintype I] [DecidableEq I] {N bound : ℕ}
    {F : FrameCover I N bound}
    {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ} {K : Region}
    {w : ArchSlice.Wire ⟨FI.of I, K⟩ ℓ σ} {a : TablePoint F.G w} {wet : w.Wet}
    {k : ℝ} {fuel : ThermalData k} {temp : Therm} {W : GridW fuel temp}
    {D : ℝ} {diag : Spin → Smooth I} {x : Crossing a wet W D diag}

set_option maxHeartbeats 400000 in
/-- This is the comparison required by `priced_registered_at`. It holds
for any registered pair of lifts on this crossing. -/
theorem Crossing.Registered.at_opening
    {issued : ArchSlice.Wire.Ticket (LetterTable.write w a.rows)} {d₀ d₁ : GL I ℤ_[2]}
    (reg : x.Registered issued d₀ d₁) (room : w.Room)
    {H : Hall} {d : SectionPorts H F.O}
    {q : EmbeddingReturn H} {y : H.Mark}
    {σ₀ : qbar →+* ℂ} (ext : q.φ.comp σ₀ = σ)
    {B G : GL I ℤ_[2]} (start : d.OpeningTicket (F := F) a q.x σ₀ issued B G)
    {b c : F.J.A →+* ℂ} {line : unitInterval → F.J.A →+* ℂ}
    (path : x.Follows (d.arcs y) b c line)
    (e : q.φ.comp (σ₀.comp a.β) = b)
    (θ : Path b c) (ψ : Path q.y y)
    (leg : ∀ t, θ t = line t)
    (along : ∀ t, StationaryFor (C := F.C) (O := F.O) F.G.cusp (θ t) (d.arcs (ψ t)) F.f)
    {U : EmbeddingReturn H → PointComparison I}
    (tr : CircleSeed.GeometricTree.Motion.liftTurn (F.A.tr (d.route q)) = (U q).move 0)
    {z : EmbeddingReturn H} {P : ℤ → GL I ℤ_[2]}
    (showing : CircleSeed.GeometricTree.Motion.Shows U 1 z q P)
    (v : Smooth I) :
    recenter (ArchSlice.Wire.Letters.placed (P 0 * (G * B)⁻¹) v) W K = recenter (ArchSlice.Wire.Letters.placed d₀ v) W K := by
  obtain ⟨r, δ, hδ, raw, conn, whole, reads, written, start, _, change⟩ := start
  obtain ⟨ray, u, p, s, h, i, j, sx, hs, hj, carry⟩ := start
  refine reg.recenter_at (P 0 * (G * B)⁻¹) ?_ rfl
  obtain ⟨arcs, first, last, affine⟩ := path
  exact x.reduction_at d q y arcs h i s hs sx (e.trans first.symm)
    (θ.cast first last) ψ (fun t => (leg t).trans (affine t).symm) along tr showing r δ hδ raw issued
    written whole reads room B G change j hj ext carry 1 1

end SectionConjecture.LogBound.SeedEstimates.RootedSweep.FrameCover
