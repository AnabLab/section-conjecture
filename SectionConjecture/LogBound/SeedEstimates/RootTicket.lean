import SectionConjecture.LogBound.SeedEstimates.TicketTurn
import SectionConjecture.LogBound.MarkedCharts.Simultaneous

/-!
# The initial ticket on a continued zero vertex

Trmark 194–212 and 426–433. Compare at the expansion point, then
restrict the path of the shared parameter ring to the original vertex.
The ticket translation acts on the same section at both ends.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.RootedSweep.Source

open AlgebraicGeometry OAI.AlgebraicGeometry.ZilberPink Tangent Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Grid
open Transport.PeriodCalibration Transport.Transit Matrix HodgeBounds
open DiagramBounds FourierGates VolumeComparison Puiseux ArchSlice
open MarkedCharts LevelFactors EtalePathAction
open scoped Alphabet

local instance rootTicketDigit : Digit := ⟨2, Nat.prime_two⟩

variable {R W : Type} [CommRing R] [CommRing W] {E : Edge R W}
    {b₀ : R →+* ℂ} {u₀ : W →+* ℂ} {a₀ : Ray E.A}
    {C : Extension E} {h₀ : E.Runs a₀ b₀ u₀}
    [Current] {O : VariationTuple} {L : TensorBand} {V : TensorPresentation O L.n}
    {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    {w : ArchSlice.Wire L ℓ σ} {l : w.Letters} {wet : w.Wet} {α : l.Program}
    {Z : Hall} {X : ArithmeticSystem 2 Z L.n} {integral : X.Integral}
    {tower : ArithmeticSystem.TorsorFrame integral} {n : ℕ}
    (d : Source C h₀ V tower n α)

/-- The `fixed` comparison in `ticket_at_landing` follows from the
original translated section at the start. The last evaluation only
reads the unshifted zero vertex. -/
theorem ticket_section [ConnectedSpace (PrimeSpectrum w.S.C.B)]
    (i : Wire.Ticket w)
    (line : w.S.C.B →+* Z.A)
    (square : d.read.comp (algebraMap w.S.C.B w.M.F.A) =
      (algebraMap Z.A (tower.T n)).comp line)
    {A : Type} [CommRing A] [ConnectedSpace (PrimeSpectrum A)]
    {vertex : w.S.C.B →+* A} (s : Sol vertex w.M.F.A)
    {u v : A →+* ℂ} (q : Line u v)
    {a b y : Z.Mark} (γ : Path.Homotopic.Quotient a b)
    (r : Z.Route (Z.loc b) (Z.loc y))
    (ia : (Z.loc a).toRingHom.comp line = u.comp vertex)
    (iy : (Z.loc y).toRingHom.comp line = v.comp vertex)
    (along : send line ia iy ((Z.sail (γ.map Z.loc)).trans r) = restrictLine vertex q)
    (t : Sol (Z.loc a).toRingHom (tower.T n))
    (first : (w.M.F.pushSol i.step (s.map u)).toRingHom = t.toRingHom.comp d.read)
    {x θ : Circle} (last : (s.map v).toRingHom = Wire.lift wet x θ 0) :
    (r.sol ((Z.sail (γ.map Z.loc)).sol t)).toRingHom.comp d.read =
      w.M.F.push i.step (Wire.lift wet x θ 0) := by
  let Q : Z.Route (Z.loc a) (Z.loc y) := (Z.sail (γ.map Z.loc)).trans r
  have eq := EtalePathAction.natural line (seat _ ia) (seat _ iy)
    d.read square Q (w.M.F.pushSol i.step (s.map u)) t first
  change (sol (send line ia iy Q) _).toRingHom = (Q.sol t).toRingHom.comp d.read at eq
  have carry : sol (restrictLine vertex q) (w.M.F.pushSol i.step (s.map u)) =
      w.M.F.pushSol i.step (s.map v) :=
    (sol_comp (restrictLine vertex q) (s.map u) (w.M.F.act i.step⁻¹).toAlgHom).trans
      (congrArg (w.M.F.pushSol i.step) (restrictLine_sol vertex u v q _ s))
  have comp : Q.sol t = r.sol ((Z.sail (γ.map Z.loc)).sol t) :=
    DFunLike.congr_fun (Hall.Route.sol_trans (Z.sail (γ.map Z.loc)) r) t
  rw [← comp]
  refine eq.symm.trans ?_
  have moved := congrArg (fun p : Line (u.comp vertex) (v.comp vertex) =>
    sol p (w.M.F.pushSol i.step (s.map u))) along
  exact (congrArg Sol.toRingHom (moved.trans carry)).trans
    (congrArg (w.M.F.push i.step) last)

variable [ConnectedSpace (PrimeSpectrum E.A)]
    {b : R →+* ℂ} {u : W →+* ℂ} {a : Ray E.A} {h : E.Runs a b u}
    {φ : Transit.Move} {base : φ.comp b₀ = b}
    {s τ : ℂ} {f : O.RayLift φ s τ} {H : Correction O} {p : End f H (Puiseux.q τ)}
    (y : Z.Mark) {j : u.comp d.map = (Z.loc y).toRingHom}
    {finish : ∀ k, u.comp (d.leg k) = O.loc p.mark k}

/-- Use the issued section at the expansion point for the comparison
with the measured shift. Only the second leg enters the analytic turn.
The passive path may end at a different point from the arithmetic return. -/
theorem ticket_from_section [ConnectedSpace (PrimeSpectrum w.S.C.B)]
    (i : Wire.Ticket w) (hp : d.Projects p y h base j finish)
    {x θ : Circle} {m : Sol u C.K} (he : d.Evaluates h x θ m φ)
    {z z₀ z₁ : Z.Mark} (q : Z.Route (Z.loc z) (Z.loc z₀))
    (γ : Path.Homotopic.Quotient z₀ z₁) (r : Z.Route (Z.loc z₁) (Z.loc y))
    (F : GL L.n ℤ_[2]) (turn : integral.trZ z₁ y r = V.tr p.route)
    (line : w.S.C.B →+* Z.A)
    (square : d.read.comp (algebraMap w.S.C.B w.M.F.A) =
      (algebraMap Z.A (tower.T n)).comp line)
    {A : Type} [CommRing A] [ConnectedSpace (PrimeSpectrum A)]
    {vertex : w.S.C.B →+* A} (row : Sol vertex w.M.F.A)
    {a₁ a₂ : A →+* ℂ} (path : Line a₁ a₂)
    (ia : (Z.loc z₀).toRingHom.comp line = a₁.comp vertex)
    (iy : (Z.loc y).toRingHom.comp line = a₂.comp vertex)
    (along : send line ia iy ((Z.sail (γ.map Z.loc)).trans r) = restrictLine vertex path)
    (first : (w.M.F.pushSol i.step (row.map a₁)).toRingHom =
      ((tower.T n).pushSol (ArithmeticSystem.toDigitRing n F)
        (q.sol (tower.frame n z))).toRingHom.comp d.read)
    (last : (row.map a₂).toRingHom = Wire.lift wet x θ 0) :
    reduceP L.R (integral.trZ z z₀ q * F⁻¹) * i.matrix α = α.down d.shift :=
  d.ticket_at_landing (wet := wet) y i hp he q γ r F turn
    (d.ticket_section i line square row path γ r ia iy along _ first last)

end SectionConjecture.LogBound.SeedEstimates.RootedSweep.Source
