import SectionConjecture.LogBound.SeedEstimates.IssuedOpening
import SectionConjecture.LogBound.SeedEstimates.TranslatedOpening
import SectionConjecture.LogBound.SeedEstimates.FrameVisits
import SectionConjecture.LogBound.MarkedCharts.FullReads
import SectionConjecture.LogBound.MarkedCharts.FullRange
import SectionConjecture.LogBound.MarkedCharts.RootLaw

/-!
# Fix the translated opening of an occupied bin

Trmark 194–212 and 370–395. The full table level and the marking
of the original closed ticket determine the frame before observing
the embedding. The lift of the translation also precedes the choice
of measured return.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.RootedSweep

open OAI.AlgebraicGeometry.ZilberPink Tangent Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Groups Matrix
open GeneratingLine ArchSlice MarkedCharts HallFrames CuspLine RoomCap
open HodgeBounds HodgeBounds.FourierGates VolumeComparison
open Transport.PeriodCalibration Puiseux LocalSplitting TraceCharts DiagramBounds
open HodgeBounds.PuiseuxBounds (Room)
open scoped Grid Alphabet

local instance tableOpeningDigit : Digit := ⟨2, Nat.prime_two⟩

variable [Current] {I : Type} [Fintype I] [DecidableEq I] {N bound : ℕ}
    {F : FrameCover I N bound}
    {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ} {K : Region}
    {w : ArchSlice.Wire ⟨FI.of I, K⟩ ℓ σ} (a : TablePoint F.G w)

local notation "edge₀" => rooted F.C F.G.cusp ℓ.d
local notation "proj₀" => projection F.C F.G.cusp ℓ.d
local notation "wire₀" => LetterTable.write w a.rows
local notation "prog₀" => LetterTable.program w a.rows

/-- Fix the two factors of the opening on the original chart.
The first factor accounts for the instruction at the zero vertex,
even if its ticket step on the translated wire is the identity. -/
theorem TablePoint.opening
    (r : Room w.S.c w.M.F w.M.e) [ConnectedSpace (PrimeSpectrum r.D)] (whole : FullRoom r)
    (δ : r.E →+* qbar) (hδ : r.Over w.M.q δ)
    (raw issued : ArchSlice.Wire.Ticket (wire₀))
    (written : raw.central.1 = (RoomEndpoint.liftThrough w.M w.U r δ hδ).marking)
    {ray : Ray (edge₀).A} {b : F.J.A →+* ℂ}
    {u : (edge F.C F.G.cusp).Deck ℓ.d →+* ℂ}
    (h : (edge₀).Runs ray b u)
    {p : F.C.W.Mark} (i : u.comp (proj₀) = (F.C.W.loc p).toRingHom)
    (σ₀ : qbar →+* ℂ) (start : b = σ₀.comp a.β) (A : GL I ℤ_[2]) :
    ∃ (j : r.D →+* (edge₀).A) (B G : GL I ℤ_[2]),
      RoomCap.Reads r ∧
      j.comp (algebraMap (Polynomial w.S.A) r.D) = rail F.C F.G.cusp ℓ.d a.table.base.toRingHom ∧
      CarriesOpening (E := edge₀) a.table r j (proj₀) δ h σ₀ i
        ((chosen F.G.full).frame a.n p) A B ∧
      w.M.F.push (a.table.deck (ArithmeticSystem.toDigitRing a.n G))
        (RoomEndpoint.liftThrough w.M w.U r δ hδ).marking = issued.central.1 ∧
      ∀ F' Q, reduceP K (Q * (G * F')⁻¹) * issued.matrix (prog₀) =
        reduceP K (Q * F'⁻¹) * raw.matrix (prog₀) := by
  have := MarkedCharts.rootLaw
  have reads : RoomCap.Reads r := whole.reads a.hole w.M.pitch whole.range
  have base : b.comp a.table.base.toRingHom = σ₀.comp w.M.q := by
    rw [start, RingHom.comp_assoc, a.origin]
  obtain ⟨j, B, hj, carry⟩ := issued_opening (hc := F.G.cusp) a.table r whole reads
    a.hole a.at_cusp (wire_order w) δ hδ h σ₀ base i ((chosen F.G.full).frame a.n p) A
  obtain ⟨G, _, push, change⟩ :=
    raw.translate_opening issued (prog₀) a.table.deck a.size (a.table.reduce a.size)
  rw [written] at push
  exact ⟨j, B, G, reads, hj, carry, push, change⟩

end SectionConjecture.LogBound.SeedEstimates.RootedSweep
