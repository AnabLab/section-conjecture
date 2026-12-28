import SectionConjecture.LogBound.CatalogueLevels.CuspRates
import SectionConjecture.LogBound.CatalogueLevels.LayerOrders

/-!
# Both pairing estimates at the actual marked address

Fxgrid 31–47 and trcal 87–102, 114–189. Use the depth and price
on the order for the horizontal estimate. At the same address and
with the same amplitude one can also use any cusp exponent above
the bound fixed before the reservation.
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

/-- The measured line, error and neighbourhood work at both speeds on
all the issued frames, including repeated visits to the same format. -/
theorem at_cusp_orders {rank : ℕ} (rates : GridInputs.CuspRates N rank)
    (same : Y.rates = rates.rates) (ranked : ∀ z, q.rank z ≤ rank)
    (orders : Y.AtOrders q m) :
  ∃ (err ρ : v.Z → ℝ) (H : ℝ) (V : ∀ z j, Set (v.T z j)),
    (∀ z, 0 < err z) ∧ (∀ z, 0 < ρ z) ∧ (∀ z j, V z j ∈ 𝓝ˢ (v.base z j)) ∧
    (∀ z, q.depth z ≤ H) ∧
    (∀ z, let h := wireBound (v.ι z) res.count res.J
          GridInputs.cap.width * (2 * h + GridInputs.cap.width) * (2 * √h * ρ z)
            ≤ ((q.cost z).e / 2) ^ 2) ∧
    ∀ᶠ i in Y.L.toFilter,
      ∀ {S : MarkedWires.Shape} (frame : JointPlan.Frame S (2 * f.π.a) d)
        (n : Request (2 * f.π.a) d → Bool → ℕ+)
        (entry : ∀ (ν : Request (2 * f.π.a) d) (j : Test),
          frame.Γ i → Fin (n ν (decide (j = .H))) → v.Z) ν j g t,
        let z := entry ν j g t
        let w := Vec.line Y.g.W i 0
        Paired.PricedEntry (v.ι z) (q.cost z) (Amplitude.dyadic (m i)) tariff.G
          (wireAmplitude (v.ι z) res.count res.J GridInputs.cap)
          (res.J + GridInputs.cap.width) (err z) r₀.D r₀.H r₀.u r₀.t r₀.C r₀.m r₀.n₀ r₀.C₀
          (A₀.holes z) (Wire.formatRows (v.ι z) (A₀.det z)) (Y.thermalSeed i).c.fuel ∧
        ArchSlice.OnGrid (v.ι z) res.count (a := Y.thermalSeed i) w res.J (q.cost z).e (ρ z)
          (Located (v.chart z) (V z) H (seedHeight u i)) ∧
        AllGrades (v.ι z) (a := Y.thermalSeed i) w N (res.bill z).η ∧
        ∀ b : TensorBand, Fintype.card b.n ≤ q.rank z →
          ∀ p : Pairing b.n, p.L < N →
            let price := err z * Amplitude.dyadic (m i)
            PairingBounds b p (a := Y.thermalSeed i) w (q.depth z) price (A₀.holes z) ∧
            ∀ c : ℝ, rates.u ≤ c →
              PairingBounds b p (a := Y.thermalSeed i) w c price (A₀.holes z) := by
  obtain ⟨err, ρ, H, V, he, hp, near, depth, small, all⟩ := orders
  refine ⟨err, ρ, H, V, he, hp, near, depth, small, ?_⟩
  filter_upwards [all, cusp_rates u Y rates same] with i paid changeRate
  intro S frame n entry ν j g t z w
  obtain ⟨bill, onGrid, grades, edges⟩ := paid frame n entry ν j g t
  refine ⟨bill, onGrid, grades, ?_⟩
  intro b hb p hP price
  have old := edges b hb p hP
  exact ⟨old, fun c hc =>
    changeRate b (hb.trans (ranked z)) p hP (q.depth z) price c (A₀.holes z) hc old⟩

end
end SectionConjecture.LogBound.CatalogueLevels.PhysicalLayer
