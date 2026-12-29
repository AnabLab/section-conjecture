import SectionConjecture.LogBound.SeedEstimates.OpeningLeaf

/-!
# Seed change on the transported ticket

Trmark 194–211 and 299–318. Transport the original marking by
the inverse of the frame comparison, then apply the prescribed
seed action. Use the same opening for the full and reduced readings.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.SectionPorts

open OAI.AlgebraicGeometry.ZilberPink Tangent Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Groups Matrix EtalePathAction
open RootedSweep GeneratingLine ArchSlice MarkedCharts HallFrames CuspLine RoomCap
open HodgeBounds HodgeBounds.FourierGates VolumeComparison
open Transport.PeriodCalibration Puiseux LocalSplitting TraceCharts DiagramBounds MovingGates
open HodgeBounds.PuiseuxBounds (Room)
open scoped Grid Alphabet

local instance effectiveSeedDigit : Digit := ⟨2, Nat.prime_two⟩

variable [Current] {I : Type} [Fintype I] [DecidableEq I] {N bound : ℕ}
    {F : FrameCover I N bound}
    {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ} {K : Region}
    {w : ArchSlice.Wire ⟨FI.of I, K⟩ ℓ σ} {a : TablePoint F.G w}
    {H : Hall} {d : SectionPorts H F.O} {p : H.Mark} {σ₀ : qbar →+* ℂ}
    {r : Room w.S.c w.M.F w.M.e} {δ : r.E →+* qbar} {hδ : r.Over w.M.q δ}
    {raw issued : ArchSlice.Wire.Ticket (LetterTable.write w a.rows)}
    {B G : GL I ℤ_[2]}

/-- Both group elements are read in the original room of this opening.
At a selected seat the row has no extra translation at zero and
the registered ticket uses its first marking. Keep both equalities explicit. -/
theorem OpeningOn.effective_seed
    (o : d.OpeningOn (F := F) a p σ₀ r δ hδ raw issued B G)
    (g t x : w.M.G) (m : w.M.F.A →+* Puiseux w.U.Var qbar)
    (read : m = w.M.F.push t⁻¹ (RoomEndpoint.liftThrough w.M w.U r δ hδ).marking)
    (wire : w.M.F.push (x * g) m = (w.γ 0).1)
    (zero : x = 1) (start : issued.step = 1) :
    let change := fun f => LevelTorsors.reduce a.size (a.table.deck.symm f)
    a.table.deck (ArithmeticSystem.toDigitRing a.n G) = g * t⁻¹ ∧
      reduceP K G = change g * (change t)⁻¹ := by
  have issuedAt : w.M.F.push g m = issued.central.1 := by
    rw [zero, one_mul] at wire
    rw [← issued.carries, start, Torsor.push_one]
    exact wire
  have same : a.table.deck (ArithmeticSystem.toDigitRing a.n G) = g * t⁻¹ := by
    apply o.deck_eq
    rw [Torsor.push_mul, ← read, issuedAt]
  refine ⟨same, ?_⟩
  dsimp only
  rw [← map_inv, ← map_mul, ← map_inv, ← map_mul, ← same, MulEquiv.symm_apply_apply]
  exact (ArithmeticSystem.toSpool_low a.size G).symm

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.SectionPorts
