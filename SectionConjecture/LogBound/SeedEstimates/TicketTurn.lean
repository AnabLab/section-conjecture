import SectionConjecture.LogBound.SeedEstimates.PassiveTicket
import SectionConjecture.LogBound.SeedEstimates.SeedTicket
import SectionConjecture.LogBound.SeedEstimates.IssuedReturn

/-!
# Read the ticket change from a projected return

Trmark 298–318 and trwindow 92–116. At one tip of the issued wire,
compare the frame continued from the common return with the one used
in the disk. The arithmetic change acts first. The analytic change
then cancels at the full finite level, before restricting to the bill.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.RootedSweep.Source

open OAI.AlgebraicGeometry.ZilberPink Tangent Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Grid
open Transport.PeriodCalibration Transport.Transit Matrix HodgeBounds
open DiagramBounds FourierGates VolumeComparison Puiseux ArchSlice
open scoped Alphabet

local instance ticketTurnDigit : Digit := ⟨2, Nat.prime_two⟩

variable {R W : Type} [CommRing R] [CommRing W] {E : Edge R W}
    [ConnectedSpace (PrimeSpectrum E.A)]
    {b₀ b : R →+* ℂ} {u₀ u : W →+* ℂ} {a₀ a : Ray E.A}
    {C : Extension E} {h₀ : E.Runs a₀ b₀ u₀} {h : E.Runs a b u}
    {φ : Transit.Move} {base : φ.comp b₀ = b}
    [Current] {O : VariationTuple} {s τ : ℂ} {f : O.RayLift φ s τ}
    {H : Correction O} {L : TensorBand} {V : TensorPresentation O L.n}
    {p : End f H (Puiseux.q τ)}
    {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    {w : ArchSlice.Wire L ℓ σ} {l : w.Letters} {wet : w.Wet} {α : l.Program}
    {Z : Hall} {X : ArithmeticSystem 2 Z L.n} {integral : X.Integral}
    {tower : ArithmeticSystem.TorsorFrame integral} {n : ℕ}
    (d : Source C h₀ V tower n α)
    (y : Z.Mark) {j : u.comp d.map = (Z.loc y).toRingHom}
    {finish : ∀ k, u.comp (d.leg k) = O.loc p.mark k}

/-- One actual comparison at a tip fixes the reset at every use of
the bin. The transport is on the same tower with the same endpoint
as the nominated cap. -/
private theorem ticket_turn (i : Wire.Ticket w) (hp : d.Projects p y h base j finish)
    {x θ : Circle} {m : Sol u C.K} (he : d.Evaluates h x θ m φ)
    (z : Z.Mark) (r : Z.Route (Z.loc z) (Z.loc y))
    (P F : GL L.n ℤ_[2])
    (turn : integral.trZ z y r = V.tr p.route * P)
    (fixed : ((tower.T n).push (ArithmeticSystem.toDigitRing n F)
        (r.sol (tower.frame n z)).toRingHom).comp d.read =
      w.M.F.push i.step (Wire.lift wet x θ 0)) :
    reduceP L.R (P * F⁻¹) * i.matrix α = α.down d.shift := by
  let v := (r.sol (tower.frame n z)).toRingHom
  let tip := Wire.lift wet x θ 0
  let g := d.continued y j m
  obtain ⟨analytic, read⟩ := d.full_frame h base p y j finish (wet := wet) hp he
  have full : (tower.T n).push (ArithmeticSystem.toDigitRing n P) v = g.toRingHom := by
    have a := congrArg Sol.toRingHom analytic
    have b' := congrArg Sol.toRingHom (tower.tr_frame n z y r)
    rw [Torsor.pushSol_toRingHom, turn, map_mul, Torsor.push_mul] at b'
    rw [Torsor.pushSol_toRingHom] at a
    have cancel := congrArg ((tower.T n).push (ArithmeticSystem.toDigitRing n
      (V.tr p.route))⁻¹) (b'.trans a.symm)
    rwa [← Torsor.push_mul, inv_mul_cancel, Torsor.push_one, ← Torsor.push_mul,
      inv_mul_cancel, Torsor.push_one] at cancel
  let D := d.deck (ArithmeticSystem.toDigitRing n (P * F⁻¹))
  have equal : w.M.F.push (D * i.step) tip = w.M.F.push d.shift tip := by
    change w.M.F.push (d.deck (ArithmeticSystem.toDigitRing n (P * F⁻¹)) * i.step)
      (Wire.lift wet x θ 0) = w.M.F.push d.shift (Wire.lift wet x θ 0)
    rw [Torsor.push_mul, ← fixed, d.push,
      ← Torsor.push_mul, ← map_mul, inv_mul_cancel_right, read]
    exact congrArg (fun t => RingHom.comp t d.read) full
  have base_eq : tip.comp (algebraMap w.S.C.B w.M.F.A) =
      (w.M.F.push d.shift tip).comp (algebraMap w.S.C.B w.M.F.A) :=
    RingHom.ext fun z => (congrArg tip ((w.M.F.act d.shift⁻¹).commutes z)).symm
  have := CompositeHeights.countable_cage w.S.C
  have eq := (w.M.F.unique_push tip _ base_eq).unique equal rfl
  exact (congrArg (fun u => u * i.matrix α) (d.reduce (P * F⁻¹)).symm).trans
    ((map_mul α.down D i.step).symm.trans (congrArg α.down eq))

/-- Start with the expansion return and the original issued frame.
Carry that sheet across the displacement and compare it with the
specified reading at one point of the corrected ray. -/
theorem ticket_at_landing (i : Wire.Ticket w) (hp : d.Projects p y h base j finish)
    {x θ : Circle} {m : Sol u C.K} (he : d.Evaluates h x θ m φ)
    {z z₀ z₁ : Z.Mark} (q : Z.Route (Z.loc z) (Z.loc z₀))
    (γ : Path.Homotopic.Quotient z₀ z₁) (r : Z.Route (Z.loc z₁) (Z.loc y))
    (F : GL L.n ℤ_[2]) (turn : integral.trZ z₁ y r = V.tr p.route)
    (fixed : (r.sol ((Z.sail (γ.map Z.loc)).sol
      ((tower.T n).pushSol (ArithmeticSystem.toDigitRing n F)
        (q.sol (tower.frame n z))))).toRingHom.comp d.read =
      w.M.F.push i.step (Wire.lift wet x θ 0)) :
    reduceP L.R (integral.trZ z z₀ q * F⁻¹) * i.matrix α = α.down d.shift := by
  refine d.ticket_turn (wet := wet) y i hp he z (throughLanding q γ r) _ F ?_ ?_
  · rw [throughLanding_tr, turn]
  · rw [← throughLanding_frame integral q γ r tower n F, Torsor.pushSol_toRingHom] at fixed
    exact fixed

end SectionConjecture.LogBound.SeedEstimates.RootedSweep.Source
