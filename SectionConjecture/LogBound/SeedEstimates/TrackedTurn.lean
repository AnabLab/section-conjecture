import SectionConjecture.LogBound.SeedEstimates.RegisteredOpening
import SectionConjecture.LogBound.SeedEstimates.SeatReturn

/-!
# The prescribed change on a measured seat

Trmark 194–212, 298–318 and 370–395. The opening on the original ticket
and the integral turn give a change at the expansion point. Continue the
very same desk mark along the passive segment before reading the grades.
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

local instance markedTurnDigit : Digit := ⟨2, Nat.prime_two⟩

variable [Current] {I : Type} [Fintype I] [DecidableEq I] {N bound : ℕ}
    {F : FrameCover I N bound}
    {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ} {K : Region}
    {w : ArchSlice.Wire ⟨FI.of I, K⟩ ℓ σ} {a : TablePoint F.G w}
    {issued : ArchSlice.Wire.Ticket (LetterTable.write w a.rows)}
    {H : Hall} {q : EmbeddingReturn H} {σ₀ : qbar →+* ℂ}
    {ports : SectionPorts H F.O}
    {shot : EmbeddingReturn H → PointComparison I} {U B G : GL I ℤ_[2]}

/-- Carry the original seat through exactly the chart substitution
used to read the paid table. The room, ticket step and the shot remain fixed. -/
def observedSeat (s : SeatReturn (F := F) ports q σ₀ a issued shot U B G)
    (ℓ' : PrescribedBranch ℂ) (σ' : qbar →+* ℂ) (hd : ℓ'.d = ℓ.d)
    (W : w.A → ℝ) (hW : ∀ j, W (w.axis j) = ℓ'.S j) (phase : w.A → Circle) :
    SeatReturn (F := F) ports q σ₀ (a.reread (F := F) ℓ' σ' hd W hW phase)
      ⟨issued.central, issued.step, issued.carries⟩ shot U B G where
  room := s.room
  δ := s.δ
  overRoom := s.overRoom
  raw := ⟨s.raw.central, s.raw.step, s.raw.carries⟩
  openOn := s.openOn.reread ℓ' σ' hd W hW phase
  z := s.z
  P := s.P
  tr := s.tr
  showing := s.showing
  zero := s.zero

variable {wet : w.Wet} {k : ℝ} {fuel : ThermalData k} {temp : Therm} {W : GridW fuel temp}
    {D : ℝ} {diag : Spin → Smooth I} {x : Crossing a wet W D diag}
    {y : H.Mark} {ψ : Path q.y y}

/-- The projected segment starts at the measured expansion and ends at
the actual landing of the crossing. The path on the desk is shared. -/
def Crossing.Tracks (x : Crossing a wet W D diag)
    (q : EmbeddingReturn H) (σ₀ : qbar →+* ℂ) (ports : SectionPorts H F.O)
    {y : H.Mark} (ψ : Path q.y y) : Prop :=
  ∃ (c : F.J.A →+* ℂ) (θ : Path (q.φ.comp (σ₀.comp a.β)) c),
    x.Follows (ports.arcs y) (q.φ.comp (σ₀.comp a.β)) c θ ∧
    ∀ t, StationaryFor (C := F.C) (O := F.O) F.G.cusp (θ t) (ports.arcs (ψ t)) F.f

open Metric

/-- Use the actual line returned by the crossing payment. The desk path
is chosen once and may be used for every detector in the same reading. -/
theorem Crossing.tracks_segment {g : ℕ} {η : ℝ}
    (χ : (Fin g → ℂ) → F.J.A →+* ℂ)
    (cont : ∀ i, ContinuousOn (fun v => χ v i) (closedBall 0 η))
    {v₀ v₁ : Fin g → ℂ} (h₀ : v₀ ∈ closedBall 0 η) (h₁ : v₁ ∈ closedBall 0 η)
    (base : χ v₀ = q.φ.comp (σ₀.comp a.β))
    (follows : x.Follows (ports.arcs y) (χ v₀) (χ v₁)
      (fun t => χ ((1 - (t : ℝ)) • v₀ + (t : ℝ) • v₁)))
    (along : ∀ t : unitInterval, StationaryFor (C := F.C) (O := F.O) F.G.cusp
      (χ ((1 - (t : ℝ)) • v₀ + (t : ℝ) • v₁)) (ports.arcs (ψ t)) F.f) :
    x.Tracks q σ₀ ports ψ := by
  let γ (t : unitInterval) := (1 - (t : ℝ)) • v₀ + (t : ℝ) • v₁
  have mem (t : unitInterval) : γ t ∈ closedBall 0 η :=
    convex_closedBall (0 : Fin g → ℂ) η h₀ h₁
      (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel _ _)
  have cγ : Continuous γ := by unfold γ; fun_prop
  have c : Continuous (fun t => χ (γ t)) :=
    continuous_points.mpr fun i => (cont i).comp_continuous cγ mem
  let θ : Path (q.φ.comp (σ₀.comp a.β)) (χ v₁) :=
    ⟨⟨_, c⟩, by simpa [γ] using base, by simp [γ]⟩
  exact ⟨χ v₁, θ, ⟨follows.1, follows.2.1.trans base, follows.2.2⟩, along⟩

/-- Every registered pair on the crossing gives the prescribed recentered
reading. The two full matrices of the payment remain unchanged. -/
theorem Crossing.Registered.at_turn {d₀ d : GL I ℤ_[2]}
    (reg : x.Registered issued d₀ d) (room : w.Room) (ext : q.φ.comp σ₀ = σ)
    (s : SeatReturn (F := F) ports q σ₀ a issued shot U B G)
    (path : x.Tracks q σ₀ ports ψ) (v : Smooth I) :
    recenter (ArchSlice.Wire.Letters.placed (U * (G * B)⁻¹) v) W K =
      recenter (ArchSlice.Wire.Letters.placed d₀ v) W K := by
  rw [s.crossing.2]
  obtain ⟨c, θ, follows, along⟩ := path
  exact reg.at_opening room ext s.crossing.1 follows rfl θ ψ (fun _ => rfl) along s.tr s.showing v

end SectionConjecture.LogBound.SeedEstimates.RootedSweep.FrameCover
end
