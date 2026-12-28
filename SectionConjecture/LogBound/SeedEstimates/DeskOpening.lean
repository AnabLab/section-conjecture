import SectionConjecture.LogBound.SeedEstimates.TableOpening
import SectionConjecture.LogBound.SeedEstimates.OpeningAt

/-!
# One full frame per issued table point

Trmark 194–212, 370–395. Fix the desk mark at the original
algebraic row. For this mark and the closed ticket the opening
and its translation precede every measured return.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.SectionPorts

open OAI.AlgebraicGeometry.ZilberPink Tangent Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Groups Matrix
open RootedSweep GeneratingLine ArchSlice MarkedCharts HallFrames CuspLine RoomCap
open HodgeBounds HodgeBounds.FourierGates VolumeComparison
open Transport.PeriodCalibration Puiseux LocalSplitting TraceCharts DiagramBounds
open HodgeBounds.PuiseuxBounds (Room)
open scoped Grid Alphabet

local instance deskOpeningDigit : Digit := ⟨2, Nat.prime_two⟩

variable [Current] {I : Type} [Fintype I] [DecidableEq I] {N bound : ℕ}
    {F : FrameCover I N bound}
    {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ} {K : Region}
    {w : ArchSlice.Wire ⟨FI.of I, K⟩ ℓ σ} (a : TablePoint F.G w)
    {H : Hall} (d : SectionPorts H F.O) (p : H.Mark) (σ₀ : qbar →+* ℂ)
    (r : Room w.S.c w.M.F w.M.e) [ConnectedSpace (PrimeSpectrum r.D)] (δ : r.E →+* qbar)

local notation "wire₀" => LetterTable.write w a.rows
local notation "prog₀" => LetterTable.program w a.rows

/-- The opening uses only the prescribed root order, desk, level
and room at the original row. -/
def AtOpening (e : ℕ+) (B : GL I ℤ_[2]) : Prop :=
  let E := rooted F.C F.G.cusp e
  let π := projection F.C F.G.cusp e
  ∃ (ray : Ray E.A) (u : (edge F.C F.G.cusp).Deck e →+* ℂ)
    (m : F.C.W.Mark) (s : Origin (withArcs F.O (d.arcs p)))
    (h : E.Runs ray (σ₀.comp a.β) u) (i : u.comp π = (F.C.W.loc m).toRingHom)
    (j : r.D →+* E.A),
    s.mark = projected F.O F.f m ∧
    (∀ arms : ∀ k, Arm E (F.O.B k) e,
      (∀ k, π.comp (F.f k).ψ = (arms k).sq.openMap) →
      AtOrigin (O := F.O) (fun k => (arms k).sq) (σ₀.comp a.β) ray (α := d.arcs p) s) ∧
    j.comp (algebraMap (Polynomial w.S.A) r.D) = rail F.C F.G.cusp e a.table.base.toRingHom ∧
    CarriesOpening (E := E) a.table r j π δ h σ₀ i
      ((chosen F.G.full).frame a.n m) (F.A.tr s.prefix) B

/-- One opening and translation, before changing the embedding or
the heights of the branch. -/
theorem desk_opening
    (whole : FullRoom r) (hδ : r.Over w.M.q δ)
    (raw issued : ArchSlice.Wire.Ticket (wire₀))
    (written : raw.central.1 = (RoomEndpoint.liftThrough w.M w.U r δ hδ).marking)
    {R : Type} [CommRing R] [Algebra (Polynomial R) F.J.A] {ev : F.J.A →+* R}
    {b : TupleIndex F.O → F.J.A} {Z : Set (TupleIndex F.O → ℂ)} {ε η : ℝ}
    {χ : R →+* ℂ} (start : χ.comp ev = σ₀.comp a.β)
    (A : TupleDisk (O := withArcs F.O (d.arcs p)) b F.f F.G.cusp ev Z ε η ℓ.d)
    (hr : 0 < ε) (he : 0 < η) (lift : DiskLift ev F.C b χ Z η)
    (fixed : (χ.comp ev).comp (algebraMap F.J.E F.J.A) = algebraMap F.J.E ℂ)
    (read : ReadsTuple (J := F.J) (withArcs F.O (d.arcs p)) b χ) :
    ∃ B G : GL I ℤ_[2], RoomCap.Reads r ∧ d.AtOpening (F := F) a p σ₀ r δ ℓ.d B ∧
      w.M.F.push (a.table.deck (ArithmeticSystem.toDigitRing a.n G))
        (RoomEndpoint.liftThrough w.M w.U r δ hδ).marking = issued.central.1 ∧
      ∀ F' Q, reduceP K (Q * (G * F')⁻¹) * issued.matrix (prog₀) =
        reduceP K (Q * F'⁻¹) * raw.matrix (prog₀) := by
  have ray := opening_at (O := F.O) A hr he lift fixed read
  rw [start] at ray
  obtain ⟨a₀, u, m, s, h, i, sx, hs⟩ := ray
  obtain ⟨j, B, G, reads, hj, carry, push, change⟩ :=
    a.opening (F := F) r whole δ hδ raw issued written h i σ₀ rfl (F.A.tr s.prefix)
  exact ⟨B, G, reads, ⟨a₀, u, m, s, h, i, j, sx, hs, hj, carry⟩, push, change⟩

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.SectionPorts
