import SectionConjecture.LogBound.CatalogueLevels.IssuedFormat
import SectionConjecture.LogBound.SeedEstimates.SeatFormat

/-!
# The price at a named seat

The same event provides the price, grades, pairing and compact grid
test for every issue using the named frame, including repeated visits
to one format on either side of a pair.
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

/-- Specialize the estimates to the fields of the issued seat. No
comparison of two independently chosen invoices is needed. -/
theorem at_seat {rank : ℕ} (rates : GridInputs.CuspRates N rank)
    (same : Y.rates = rates.rates) (ranked : ∀ z, q.rank z ≤ rank)
    (orders : Y.AtOrders q m)
    (large : ∀ z b, P.N z b ≤ N ∧ P.bound z b ≤ A₀.det z) :
  ∃ (err ρ : P.Z → ℝ) (H : ℝ),
    (∀ z, 0 < err z) ∧ (∀ z, 0 < ρ z) ∧ (∀ z, q.depth z ≤ H) ∧
    ∀ᶠ i in Y.L.toFilter,
      ∀ {S : MarkedWires.Shape} (frame : JointPlan.Frame S (2 * f.π.a) d)
        (_ : Request (2 * f.π.a) d) (_ : frame.Γ i) (z : P.Z)
        (F : SeatFormat res.J _) (_ : F = P.seatFormat res z (large z)),
        let w := Vec.line Y.g.W i 0
        let ι := LeafSeat.cols F.I
        let K := F.budget.wireCost (T := GridInputs.cap) le_rfl (2 * r₀.n₀ + 1)
          (q.depth z) tariff.M₀
        let h := wireBound ι F.m res.J
        GridInputs.cap.width * (2 * h + GridInputs.cap.width) * (2 * √h * ρ z)
            ≤ (K.e / 2) ^ 2 ∧
        Paired.PricedEntry ι K (Amplitude.dyadic (m i)) tariff.G
          (wireAmplitude ι F.m res.J GridInputs.cap)
          (res.J + GridInputs.cap.width) (err z) r₀.D r₀.H r₀.u r₀.t r₀.C r₀.m r₀.n₀ r₀.C₀
          (A₀.holes z) (Wire.formatRows ι F.det) (Y.thermalSeed i).c.fuel ∧
        ArchSlice.OnGrid ι F.m (a := Y.thermalSeed i) w res.J K.e (ρ z)
          (Located (ι := ι) (fun j : Σ b, (F.cover b).Tag => (F.cover j.1).G.chart)
            (fun j : Σ b, (F.cover b).Tag => (F.cover j.1).V j.2) H (seedHeight u i)) ∧
        AllGrades ι (a := Y.thermalSeed i) w F.N F.budget.η ∧
        ∀ b : TensorBand, Fintype.card b.n ≤ q.rank z →
          ∀ p : Pairing b.n, p.L < F.N →
            PairingBounds b p (a := Y.thermalSeed i) w (q.depth z)
              (err z * Amplitude.dyadic (m i)) (A₀.holes z) := by
  obtain ⟨err, ρ, H, he, hp, depth, small, all⟩ :=
    Y.at_issued_format q m rates same ranked orders
  refine ⟨err, ρ, H, he, hp, depth, ?_⟩
  filter_upwards [all] with i good
  intro S frame ν g z F hF
  subst F
  obtain ⟨price, grid, grades, both⟩ := good frame ν g z
  exact ⟨small z, price, P.seat_grid res z (large z) _ grid, grades,
    fun b hb p hP => (both b hb p hP).1⟩

end
end SectionConjecture.LogBound.CatalogueLevels.PhysicalLayer
