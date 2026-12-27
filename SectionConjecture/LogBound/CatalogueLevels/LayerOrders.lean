import SectionConjecture.LogBound.SeedEstimates.RateOrders
import SectionConjecture.LogBound.CatalogueLevels.PricedTours

/-!
# The original reserved grid at every issued address

Trchoice 371–425 and trcal 114–189, 238–312. Fix the list at the speed
of the layer. Once an amplitude passes the joint tests, use all the
reserved charts at once. No intersection over the individual frames
of the growing population is required.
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

/-- The estimates needed to seat the tours at the actual addresses,
with the charge and the rank taken from their original formats. -/
def AtOrders : Prop :=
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
          ∀ p : Pairing b.n, p.L < N → PairingBounds b p (a := Y.thermalSeed i)
            w (q.depth z) (err z * Amplitude.dyadic (m i)) (A₀.holes z)

/-- Apply the tests of this layer once, using the reservation before issue
and the demand list prepared before the amplitude. -/
theorem at_orders (hN : A₀.N ≤ N)
    (paid : Y.TourTests r₀.D r₀.H r₀.u r₀.t r₀.C r₀.m r₀.n₀ r₀.C₀
      tariff.G tariff.M₀ q.list m) : Y.AtOrders q m := by
  obtain ⟨err, ρ, H, he, hp, large, small, charts⟩ :=
    paid v.ι (fun _ => res.count) (fun _ => 2 * r₀.n₀ + 1) (fun _ => tariff.M₀)
      q.rank A₀.holes A₀.det q.depth res.J _ res.bill q.index q.price (fun _ => le_rfl) q.reaches
  obtain ⟨V, mem, tests⟩ := charts v.chart v.base v.punctured (A₀.plays N hN) v.compact
  exact ⟨err, ρ, H, V, he, hp, mem, large, small, tests⟩

end
end SectionConjecture.LogBound.CatalogueLevels.PhysicalLayer
