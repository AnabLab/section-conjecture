import SectionConjecture.LogBound.SeedEstimates.IssuedReturn
import SectionConjecture.LogBound.MarkedCharts.ThroughSection

/-!
# The projected tuple on the same continued source

The comparison on the full frame precedes restriction to the issued
wire. It uses the specified section through both tests on the chart.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.RootedSweep.Source

open OAI.AlgebraicGeometry.ZilberPink Tangent Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Grid
open Transport.PeriodCalibration Transport.Transit Matrix HodgeBounds
open DiagramBounds FourierGates VolumeComparison Puiseux ArchSlice
open TorusCharts.LevelMarkings MarkedCharts.LevelFactors Arith
open scoped Alphabet

local instance projectedFrameDigit : Digit := ⟨2, Nat.prime_two⟩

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

/-- Use the projected path for the system component of the nominated
tuple. Both the full transport and the analytic reading refer to the
same solution, even when their base maps are named differently. -/
theorem projected_frame (hp : d.Projects p y h base j finish)
    {x θ : Circle} {m : Sol u C.K} (he : d.Evaluates h x θ m φ)
    {I J K : Type} [Fintype J] [Field K] {v : Option Nat.Primes}
    {units : I → Z.Aˣ} {c : Z.A →+* K} {ι : K →+* completedAt v}
    (chart : ChartEnd units c ι J) (e : completedAt v →+* ℂ) (q : chart.Above e)
    (t : Sol c (tower.T n)) (S : Sol chart.ρ (tower.T n))
    (first : ∀ r, ι (t r) = eval ι chart.z (S r).val)
    (last : ∀ r, e (eval ι chart.w (S r).val) = m (d.lift r)) :
    let g := EtalePathAction.sol (chart.project e q) (t.map (e.comp ι))
    g.toRingHom = (d.continued y j m).toRingHom ∧
    (tower.T n).push (ArithmeticSystem.toDigitRing n (V.tr p.route)) g.toRingHom =
      (tower.frame n y).toRingHom ∧
    w.M.F.push d.shift (Wire.lift wet x θ 0) = g.toRingHom.comp d.read := by
  intro g
  have same : g.toRingHom = (d.continued y j m).toRingHom :=
    chart.through_section e q t S (d.continued y j m) first last
  have frame := d.full_frame h base p y j finish (wet := wet) hp he
  refine ⟨same, ?_, ?_⟩
  · rw [same]
    exact congrArg Sol.toRingHom frame.1
  · exact frame.2.trans (congrArg (fun f => f.comp d.read) same.symm)

end SectionConjecture.LogBound.SeedEstimates.RootedSweep.Source
