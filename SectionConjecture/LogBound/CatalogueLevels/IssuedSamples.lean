import SectionConjecture.LogBound.CatalogueLevels.SeatEvent
import SectionConjecture.LogBound.SeedEstimates.PreparedIssue

/-!
# Moving price of a prepared issue

Trchoice 348–425 and trcal 87–102. Apply the simultaneous event at
the issued frame and retain the grid used for the price. The thermal
exponent, scalar parameters and analytic tolerances come from the
other parts of the issue.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.CatalogueLevels.PhysicalLayer

noncomputable section

open SAV AV SmallDivision Counterexample.Coordinates.Prepared
open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open Filter Topology Flags JointPlan Realization RowAssembly.Lists JointInputs RetainedTests
open MeasuredFlags OAI.AlgebraicGeometry.ZilberPink.Nonstandard

attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {B : Disk l.T ℂ_[p]} {t : ℕ}

variable [NumberField f.π.F] [Algebra f.π.F ℂ]
  {d : ℕ} {R : Roof qbar Set.univ}

open Schanuel HodgeBounds HodgeBounds.DiagramBounds Schanuel.ThermalPrice
open Construction BoundaryCosts PriceBounds SeedEstimates SeedEstimates.ArchSlice
open OAI.AlgebraicGeometry.ZilberPink
open scoped Grid Alphabet

local instance : InterpolationSystem := recovery.sky
local instance : GlobalRecentering := GlobalRecentering.holds
local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance : Arena.Facts := Arena.Facts.holds

variable {a : RowAssembly.Lists r E D B t d R} {place : Reverse.Place p}
  {ha : r.Affine} {hc : a.Costs place} {z : Construction.Regime} {sel : ℕ → ℕ → ℕ → ℕ}
  {u : ((RowAssembly.Lists.design ha hc z).plan.experiments sel).s.Schedule}

open Transport HodgeState CalibratedSides ChosenModes

variable {N l₀ : ℕ} (Y : PhysicalLayer u N l₀)

open PassiveWindows ProductDisks Schanuel.MovingFlags LimitStates

open Transport.PeriodCalibration MumfordTate.Spec

open TourFormats CircleSeed.OrdinaryTree

variable {P : FramePages} {r₀ : WireLimits} {tariff : r₀.Tariff}
  {h d₁ : ℕ} {b₀ : Scales.Band} {δ Bc L : ℝ} {hδ : 0 < δ} {hB : 0 ≤ Bc}
  {res : P.formats.Reservation h d₁ b₀ hδ hB L} {A₀ : P.formats.Bounds r₀}
  (q : TourFormats.Orders res A₀ tariff Y.rates.speed) (m : ℕ → ℕ)


open SeedEstimates.M5

/-- Insert the prices of this format in the constants of the pair. -/
def formatConstants (i : ℕ) (z : P.Z) (err ρ H : ℝ) (K : PairConstants) :
    PairConstants :=
  { K with
    η := Amplitude.dyadic (m i)
    G := tariff.G
    M := tariff.M₀
    L := 2 * r₀.n₀ + 1
    H := q.depth z
    Hc := H
    err := err
    ρ := ρ
    D₀ := r₀.D
    H₀ := r₀.H
    u₀ := r₀.u
    t₀ := r₀.t
    C₀ := r₀.C
    m₀ := r₀.m
    n₀ := r₀.n₀
    jets := r₀.C₀
    h := A₀.holes z
    rank := q.rank z }

local notation "acc" => Book.accuracy (PassiveWindows.allowance (δ / 100) Bc / 4 / 2)
  (5 * Request.count h d₁)

set_option maxHeartbeats 400000 in
/-- One grid event prices all occurrences of each reserved format.
In particular the calculations do not depend on the replica index. -/
theorem issued_samples [Tangent.Current] {rank : ℕ} (rates : GridInputs.CuspRates N rank)
    (same : Y.rates = rates.rates) (ranked : ∀ z, q.rank z ≤ rank)
    (orders : Y.AtOrders q m)
    (large : ∀ z b, P.N z b ≤ N ∧ P.bound z b ≤ A₀.det z) :
  ∃ (err ρ : P.Z → ℝ) (H : ℝ),
    (∀ z, 0 < err z) ∧ (∀ z, 0 < ρ z) ∧ (∀ z, q.depth z ≤ H) ∧
    ∀ᶠ i in Y.L.toFilter, letI := (Y.V i).c.fuel.regular
      letI := (Y.V i).laws
      ∀ {S : MarkedWires.Shape} (frame : JointPlan.Frame S (2 * f.π.a) d)
        (_ : Request (2 * f.π.a) d) (_ : frame.Γ i) (z : P.Z)
        {F : OccurrenceFormat} {x : F.Entry (seedHeight u i) res.J (acc)}
        {X X' : Type} [AddCommGroup X] [AddCommGroup X']
        (iss : PreparedIssue (w := (Register.schedule u r.round).scale i) x X X')
        (K : PairConstants),
        (⟨iss.B, iss.I, iss.m, iss.N, iss.det, iss.cover, iss.budget⟩ : SeatFormat res.J (acc)) =
            P.seatFormat res z (large z) →
          PairSample iss (Y.V i) (Vec.line Y.g.W i 0)
            (Y.formatConstants q m i z (err z) (ρ z) H K) := by
  obtain ⟨err, ρ, H, he, hp, depth, all⟩ := Y.at_seat q m rates same ranked orders large
  refine ⟨err, ρ, H, he, hp, depth, ?_⟩
  filter_upwards [all] with i good
  let := (Y.V i).c.fuel.regular
  let := (Y.V i).laws
  intro S frame ν g z F x X X' _ _ iss K hF
  obtain ⟨small, price, grid, grades, pair⟩ := good frame ν g z _ hF
  exact ⟨hp z, small, price, grades, pair, depth z, grid⟩

end
end SectionConjecture.LogBound.CatalogueLevels.PhysicalLayer
