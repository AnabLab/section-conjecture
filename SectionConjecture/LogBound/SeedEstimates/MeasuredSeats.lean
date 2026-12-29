import SectionConjecture.LogBound.SeedEstimates.SeatPayment
import SectionConjecture.LogBound.SeedEstimates.PreparedIssue

/-!
# The rows used in a measured pair

Trmark 298–318 and 370–395, trwindow 92–116. An issued seat fixes
the opening of the ticket before observation. Reuse it at the selected
branch, paying the points of the observed table on the common desk path.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.M5

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter
open Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice DigitWindows LimitStates
open Construction BoundaryCosts Schanuel.ThermalPrice HodgeState Transport.PeriodCalibration
open CircleSeed OrdinaryTree LeafSeat MarkedWires Grid Groups JointPlan.DiskCentre
open Nonstandard Matrix MarkedCharts MovingGates MumfordTate.Spec ArchSlice Wire.Letters
open RootedSweep
open scoped Grid Alphabet UpperHalfPlane

local instance measuredRowInterpolationSystem : InterpolationSystem := recovery.sky
local instance measuredRowOriginalSpaceLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance measuredRowArenaFacts : Arena.Facts := Arena.Facts.holds

open Availability MarkedSystems CircleSeed.GeometricTree.Ordinary

namespace PreparedIssue

variable [Tangent.Current] {F₀ : ArchSlice.OccurrenceFormat} {w : ℕ} {J ε : ℝ}
    {x : F₀.Entry ((w ^ 2 : ℕ) : ℝ) J ε} {X X' : Type} [AddCommGroup X]
    [AddCommGroup X'] (iss : PreparedIssue x X X')
    {Uf : Ultrafilter ℕ} {τ : ℕ → ℕ} {A : ∀ i, Thermal (VolumeComparison.tick (τ i))}
    (a : ThermalSamples.Sample ((w ^ 2 : ℕ) : ℝ) Uf τ A) [a.c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
    (W : GridW (retained a) GridInputs.cap) (K : PairConstants)
    {ℓ' : PrescribedBranch ℂ} {σ' : qbar →+* ℂ} {S : F₀.Y → ℝ} (rd : iss.Read ℓ' σ' S)

/-- The actual bin selected by this leaf at the issued grade. -/
def leafBin (l : iss.Λ) : Σ b, Bin iss.R b :=
  ⟨(iss.seats l).block, iss.band.preimage w, (iss.seats l).grade iss.grade⟩

/-- Exactly the occupied bins where the central input enters the page.
Different leaves reading the same bin therefore use one reset. -/
def HasIssuedLeaf (b : iss.B) (g : Bin iss.R b) : Prop :=
  Occupied iss.plan b g ∧ ∃ l, iss.leafBin l = ⟨b, g⟩

/-- Fields consumed together by the measured pair. The paid marks use
the full matrices, even when the comparison is only on a finite band. -/
structure RowPayment where
  d₀ : ∀ j (l : Bin iss.R j), Occupied iss.plan j l → GL (cols iss.I j) ℤ_[2]
  d : ∀ j (l : Bin iss.R j), Occupied iss.plan j l → GL (cols iss.I j) ℤ_[2]
  paid : ∀ j (l : Bin iss.R j), Occupied iss.plan j l → Spin → Smooth (cols iss.I j)
  rows : ∀ j l h, RegisteredRow iss.plan iss.cover rd.observed.wire rd.observed.point
    rd.observed.ticket W K.H K.L
    ((iss.onTable rd.observed).marks (homeFlags iss.band w iss.home iss.pick iss.request
      iss.plan) (rootAngle ℓ')) j l h (d₀ j l h) (d j l h) (paid j l h)
  same : ∀ z : ℂ, ‖z‖ = Real.exp (-ℓ'.S true) → ∀ α ∈ Set.range (rootAngle ℓ'),
    ∀ l, let j := (iss.seats l).block
      ∀ h : Occupied iss.plan j ⟨iss.band.preimage w, iss.pick j⟩,
        recenter (iss.central iss.request j (iss.band.preimage w) (iss.pick j) z α) W
            (iss.band.preimage w) =
          recenter (placed (d₀ j ⟨iss.band.preimage w, iss.pick j⟩ h)
            (iss.home iss.request j (iss.band.preimage w) (iss.pick j) z α)) W
            (iss.band.preimage w)
  issue : ∀ j l occ, (rd.observed.written j l occ).Issued ((w ^ 2 : ℕ) : ℝ) K.D₀ K.H₀ K.u₀
    K.t₀ K.C₀ K.m₀ K.n₀ K.jets
  holes : ∀ j l occ, (rd.observed.written j l occ).S.C.holes.card ≤ K.h
  deep : ∀ j l occ, Moving.firstJets ≤ (rd.observed.written j l occ).C

set_option quotPrecheck false in
local notation "diag₀" => (iss.onTable rd.observed).marks
  (homeFlags iss.band w iss.home iss.pick iss.request iss.plan) (rootAngle ℓ')

set_option maxHeartbeats 400000 in
/-- Price the actual issue separately on every occupied bin. The reset
for the direct test needs only the seated bins. It is compared before
changing the chart or choosing any planted pair. -/
theorem marked_rows {reg : Regime}
    (adm : PairAdmission iss reg K) (smp : PairSample iss a W K)
    [∀ b g h, IsDomain (rd.observed.wire b g h).S.A]
    (height : 0 < K.m₀) (route : 0 ≤ K.D₀) (cost : 0 ≤ K.H₀)
    (lower : 0 < K.u₀) (sampling : 0 < K.t₀) (upper : 0 ≤ K.C₀)
    (charge : K.C₀ ≤ K.H) (size : (K.jets : ℝ) ≤ K.H)
    (len : 2 * K.n₀ + 1 ≤ K.L) (small : Real.exp (-((w ^ 2 : ℕ) : ℝ) / 4) ≤ 1/8)
    (issue : ∀ b g h, (rd.observed.wire b g h).Issued ((w ^ 2 : ℕ) : ℝ)
      K.D₀ K.H₀ K.u₀ K.t₀ K.C₀ K.m₀ K.n₀ K.jets)
    (jets : ∀ b g h, 1 ≤ (rd.observed.wire b g h).C)
    {H : Hall} {q : EmbeddingReturn H} {σ₀ : qbar →+* ℂ}
    (ext : q.φ.comp σ₀ = σ') {y : H.Mark} (ψ : Path q.y y)
    (ports : ∀ b g, iss.HasIssuedLeaf b g → SectionPorts H (iss.cover b).O)
    (shot : ∀ b g, iss.HasIssuedLeaf b g → EmbeddingReturn H → PointComparison (cols iss.I b))
    (turn opening change : ∀ b g, iss.HasIssuedLeaf b g → GL (cols iss.I b) ℤ_[2])
    (start : ∀ b g h s, SectionPorts.SeatReturn (F := iss.cover b) (ports b g s) q σ₀
      (iss.table.point b g h) (iss.table.ticket b g h) (shot b g s) (turn b g s) (opening b g s) (change b g s))
    (central : ∀ z : ℂ, ‖z‖ = Real.exp (-ℓ'.S true) → ∀ α ∈ Set.range (rootAngle ℓ'),
      ∀ b (g : Bin iss.R b) (s : iss.HasIssuedLeaf b g),
        iss.central iss.request b g.r g.g z α =
          placed (turn b g s * (change b g s * opening b g s)⁻¹) (iss.home iss.request b g.r g.g z α))
    (travel : ∀ b g h, (rd.observed.wire b g h).Room → ∀ wet : (rd.observed.wire b g h).Wet,
      ∃ c : FrameCover.Crossing (rd.observed.point b g h) wet W K.H
          (fun θ => diag₀ θ b g.r g.g),
        Real.exp (-(((w ^ 2 : ℕ) : ℝ) ^ K.t₀)) ≤ c.atEnd.δ ∧
        4 * Real.exp (-(K.u₀ * ((w ^ 2 : ℕ) : ℝ))) ≤ c.r₀ ∧
        ∀ s : iss.HasIssuedLeaf b g, c.Tracks q σ₀ (ports b g s) ψ) :
    Nonempty (iss.RowPayment a W K rd) := by
  let r : WireLimits := ⟨K.D₀, K.H₀, K.u₀, K.t₀, K.C₀, K.m₀, K.n₀, K.jets,
    height, route, cost, lower, sampling, upper⟩
  obtain ⟨d₀, d, paid, rows, same⟩ := paid_marked_rows iss.plan iss.cover
    rd.observed.wire rd.observed.point rd.observed.ticket W K.H K.L diag₀ r
    smp.price issue adm.holes jets charge size len small ext ψ iss.HasIssuedLeaf ports shot turn opening change
    (fun b g h s => FrameCover.observedSeat (start b g h s) ℓ' σ' rd.hd (S ∘ iss.onChart.wire b g h)
      (iss.onChart.axis ℓ' S rd.W rd.hW rd.hS b g h) (rd.ψ ∘ iss.onChart.wire b g h)) travel
  refine ⟨⟨d₀, d, paid, rows, ?_, fun j l occ => LetterTable.issued _ _ (issue j l occ),
    adm.holes, adm.deep⟩⟩
  intro z hz α hα l j h
  let g : Bin iss.R j := ⟨iss.band.preimage w, iss.pick j⟩
  have s : iss.HasIssuedLeaf j g := by
    refine ⟨h, l, ?_⟩
    unfold leafBin
    rw [iss.picked l]
  exact (congrArg (fun v => recenter v W (iss.band.preimage w))
    (central z hz α hα j g s)).trans (same j g h s _)

end PreparedIssue
end SectionConjecture.LogBound.SeedEstimates.M5
end
