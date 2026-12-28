import SectionConjecture.LogBound.CatalogueLevels.CuspOrders

/-!
# Moving prices and grid comparisons on the original issued chart

Trchoice 348–425 and trcal 87–102. The price and grid event at a
marked address serves every requested format of the reservation.
Restrict the neighbourhood to its original compact set so the chart
of the ticket is independent of later choices of the speed and shift.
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

variable {v : TourFormats} {r₀ : WireLimits} {tariff : r₀.Tariff}
  {h d₁ : ℕ} {b₀ : Scales.Band} {δ Bc L : ℝ} {hδ : 0 < δ} {hB : 0 ≤ Bc}
  {res : v.Reservation h d₁ b₀ hδ hB L} {A₀ : v.Bounds r₀}
  (q : TourFormats.Orders res A₀ tariff Y.rates.speed) (m : ℕ → ℕ)

/-- One event for all issued formats, including formats used more
than once and ones selected after the amplitude. The address is needed
only to instantiate the universal tests of the physical layer. -/
theorem at_issued_format {rank : ℕ} (rates : GridInputs.CuspRates N rank)
    (same : Y.rates = rates.rates) (ranked : ∀ z, q.rank z ≤ rank)
    (orders : Y.AtOrders q m) :
  ∃ (err ρ : v.Z → ℝ) (H : ℝ),
    (∀ z, 0 < err z) ∧ (∀ z, 0 < ρ z) ∧
    (∀ z, q.depth z ≤ H) ∧
    (∀ z, let h := wireBound (v.ι z) res.count res.J
          GridInputs.cap.width * (2 * h + GridInputs.cap.width) * (2 * √h * ρ z)
            ≤ ((q.cost z).e / 2) ^ 2) ∧
    ∀ᶠ i in Y.L.toFilter,
      ∀ {S : MarkedWires.Shape} (frame : JointPlan.Frame S (2 * f.π.a) d)
        (_ : Request (2 * f.π.a) d) (_ : frame.Γ i) (z : v.Z),
        let w := Vec.line Y.g.W i 0
        Paired.PricedEntry (v.ι z) (q.cost z) (Amplitude.dyadic (m i)) tariff.G
          (wireAmplitude (v.ι z) res.count res.J GridInputs.cap)
          (res.J + GridInputs.cap.width) (err z) r₀.D r₀.H r₀.u r₀.t r₀.C r₀.m r₀.n₀ r₀.C₀
          (A₀.holes z) (Wire.formatRows (v.ι z) (A₀.det z)) (Y.thermalSeed i).c.fuel ∧
        ArchSlice.OnGrid (v.ι z) res.count (a := Y.thermalSeed i) w res.J (q.cost z).e (ρ z)
          (Located (v.chart z) (v.base z) H (seedHeight u i)) ∧
        AllGrades (v.ι z) (a := Y.thermalSeed i) w N (res.bill z).η ∧
        ∀ b : TensorBand, Fintype.card b.n ≤ q.rank z →
          ∀ p : Pairing b.n, p.L < N →
            let price := err z * Amplitude.dyadic (m i)
            PairingBounds b p (a := Y.thermalSeed i) w (q.depth z) price (A₀.holes z) ∧
            ∀ c : ℝ, rates.u ≤ c →
              PairingBounds b p (a := Y.thermalSeed i) w c price (A₀.holes z) := by
  obtain ⟨err, ρ, H, V, he, hp, near, depth, small, all⟩ :=
    Y.at_cusp_orders q m rates same ranked orders
  refine ⟨err, ρ, H, he, hp, depth, small, ?_⟩
  filter_upwards [all] with i good
  intro S frame ν g z
  obtain ⟨price, grid, grades, both⟩ :=
    good frame (fun _ _ => 1) (fun _ _ _ _ => z) ν .F g ⟨0, by simp⟩
  refine ⟨price, ?_, grades, both⟩
  intro R p hp
  obtain ⟨bank, visit⟩ := grid p hp
  refine ⟨bank, ?_⟩
  intro marks b θ loc
  obtain ⟨tag, pt, hit, accepted, hB, hF⟩ := loc
  exact visit marks b θ
    ⟨tag, pt, subset_of_mem_nhdsSet (near z ⟨b.1, tag⟩) hit, accepted, hB, hF⟩

end
end SectionConjecture.LogBound.CatalogueLevels.PhysicalLayer
