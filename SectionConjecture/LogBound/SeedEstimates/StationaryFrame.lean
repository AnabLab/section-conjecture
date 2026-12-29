import SectionConjecture.LogBound.SeedEstimates.AlgebraicCap
import SectionConjecture.LogBound.SeedEstimates.RoomTicket

/-!
# Compare the issued frame at the stationary ray

Trmark 197–212 and 426–433. Read the issued frame after the arithmetic
return with its own prefix removed. The prefix of the destination
cancels against the normalization of the source sheet on the cap.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.RootedSweep.Source

open OAI.AlgebraicGeometry.ZilberPink Tangent Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Grid
open Transport.PeriodCalibration Transport.Transit Matrix HodgeBounds
open DiagramBounds FourierGates VolumeComparison Puiseux ArchSlice
open TraceCharts MarkedCharts EtalePathAction Specialize
open HodgeBounds.PuiseuxBounds (Room)
open scoped Alphabet

local instance stationaryFrameDigit : Digit := ⟨2, Nat.prime_two⟩

variable {R W : Type} [CommRing R] [CommRing W] {E : Edge R W}
    [ConnectedSpace (PrimeSpectrum E.A)] [Current]
    {b : R →+* ℂ} {u₀ u : W →+* ℂ} {a₀ a : Ray E.A}
    {C : Extension E} {h₀ : E.Runs a₀ b u₀} {h : E.Runs a b u}
    {O : VariationTuple} {L : TensorBand} {V : TensorPresentation O L.n}
    {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    {w : ArchSlice.Wire L ℓ σ} {l : w.Letters} {wet : w.Wet} {α : l.Program}
    {Z : Hall} {X : ArithmeticSystem 2 Z L.n} {integral : X.Integral}
    {tower : ArithmeticSystem.TorsorFrame integral} {n : ℕ}
    (d : Source C h₀ V tower n α) (r : Room w.S.c w.M.F w.M.e)
    [ConnectedSpace (PrimeSpectrum r.D)]
    (δ : r.E →+* qbar) (hδ : r.Over w.M.q δ)

local notation "M₀" => RoomEndpoint.liftThrough w.M w.U r δ hδ

omit [ConnectedSpace (PrimeSpectrum E.A)] in
/-- The comparison on the full frame is made before passing to the
line. The change on the original ticket is computed at the same level. -/
theorem stationary_frame {z : Z.Mark} (q : Z.Route (Z.loc z) (Z.loc d.y₀))
    (F A P : GL L.n ℤ_[2]) (turn : integral.trZ z d.y₀ q * A = V.tr d.o.prefix * P) :
    w.M.F.push (d.deck (ArithmeticSystem.toDigitRing n (P * F⁻¹)))⁻¹
        (d.m₀.toRingHom.comp (d.lift.comp d.read)) =
      ((tower.T n).push (ArithmeticSystem.toDigitRing n (F * A⁻¹))
        (q.sol (tower.frame n z)).toRingHom).comp d.read := by
  let v := (q.sol (tower.frame n z)).toRingHom
  have carried := congrArg Sol.toRingHom (tower.tr_frame n z d.y₀ q)
  rw [Torsor.pushSol_toRingHom, d.first] at carried
  have h : integral.trZ z d.y₀ q = V.tr d.o.prefix * (P * A⁻¹) := by
    rw [← mul_assoc, ← turn, mul_inv_cancel_right]
  rw [h, map_mul, Torsor.push_mul] at carried
  have same : d.m₀.toRingHom.comp d.lift =
      (tower.T n).push (ArithmeticSystem.toDigitRing n (P * A⁻¹)) v := by
    have c := congrArg ((tower.T n).push (ArithmeticSystem.toDigitRing n
      (V.tr d.o.prefix))⁻¹) carried
    rw [← Torsor.push_mul, inv_mul_cancel, Torsor.push_one, ← Torsor.push_mul,
        inv_mul_cancel, Torsor.push_one] at c
    exact c.symm
  rw [← RingHom.comp_assoc, same, ← map_inv, ← map_inv, d.push,
    ← Torsor.push_mul, ← map_mul, _root_.mul_inv_rev, inv_inv, mul_assoc,
    ← mul_assoc P⁻¹, inv_mul_cancel, one_mul]

end SectionConjecture.LogBound.SeedEstimates.RootedSweep.Source
