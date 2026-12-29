import SectionConjecture.LogBound.CatalogueLevels.IssuedSamples

/-!
# Sample prices at all the original marks of the ordinary readings

Trchoice 348–425 and trcal 87–102. Apply the common grid event before
choosing an alternative or a successful replica. Reindex the issues by
the supplied equality of mark counts and use the constants appearing
in the ordinary pick. Neither the frame nor its bill is reselected.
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

attribute [local instance] JointPlan.Frame.finite

local notation "acc" => Book.accuracy (PassiveWindows.allowance (δ / 100) Bc / 4 / 2)
  (5 * Request.count h d₁)
local notation "RQ" => Request (2 * f.π.a) d

set_option maxHeartbeats 400000 in
/-- The sample input to `paidCharts_of_issues`. Use the receipt marks
at replica zero as `marks`, the issued table marks as `issued`, the
moving component of the reserved invoice as `tag` and the constant
size `tariff.M₀`. The frame equality in `atSeat` includes the
entire moving budget and the cover on the actual windows. -/
theorem issued_at_marks [Tangent.Current] {rank : ℕ} (rates : GridInputs.CuspRates N rank)
    (same : Y.rates = rates.rates) (ranked : ∀ z, q.rank z ≤ rank)
    (orders : Y.AtOrders q m)
    (large : ∀ z b, P.N z b ≤ N ∧ P.bound z b ≤ A₀.det z)
    {S : MarkedWires.Shape} (fr : JointPlan.Frame S (2 * f.π.a) d)
    {Alt : ℕ → Type} (marks issued : ∀ i, RQ → Alt i → ℕ)
    {X X' : ℕ → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (X' i)]
    {F : ∀ i (ν : RQ) (alt : Alt i) (j : Test), j ≠ .H → Fin (issued i ν alt) → OccurrenceFormat}
    {occ : ∀ i ν alt j hj l, (F i ν alt j hj l).Entry (seedHeight u i) res.J (acc)}
    (issue : ∀ i ν alt j hj l, PreparedIssue (w := (Register.schedule u r.round).scale i)
      (occ i ν alt j hj l) (X i) (X' i))
    (tag : ∀ i (ν : RQ) (alt : Alt i) (j : Test), j ≠ .H → Fin (marks i ν alt) → P.Z)
    (atSeat : ∀ᶠ i in Y.L.toFilter, ∀ ν alt (j : Test) (hj : j ≠ .H) l
      (heq : marks i ν alt = issued i ν alt),
      let v := issue i ν alt j hj (Fin.cast heq l)
      (⟨v.B, v.I, v.m, v.N, v.det, v.cover, v.budget⟩ : SeatFormat res.J (acc)) =
        P.seatFormat res (tag i ν alt j hj l) (large _)) :
    ∃ (err ρ : P.Z → ℝ) (H : ℝ),
      (∀ z, 0 < err z) ∧ (∀ z, 0 < ρ z) ∧ (∀ z, q.depth z ≤ H) ∧
      ∀ᶠ i in Y.L.toFilter, letI := (Y.V i).c.fuel.regular
        letI := (Y.V i).laws
        ∀ ν alt (j : Test) (hj : j ≠ .H) l (heq : marks i ν alt = issued i ν alt)
          (e : ℝ) (K : PairConstants),
          let z := tag i ν alt j hj l
          PairSample (issue i ν alt j hj (Fin.cast heq l)) (Y.V i) (Vec.line Y.g.W i 0)
            ((Y.formatConstants q m i z (err z) (ρ z) H K).fix e
              (Amplitude.dyadic (m i)) tariff.G tariff.M₀ (PassiveWindows.allowance (δ / 100) Bc)) := by
  obtain ⟨err, ρ, H, he, hp, hH, event⟩ := Y.issued_samples q m rates same ranked orders large
  refine ⟨err, ρ, H, he, hp, hH, ?_⟩
  filter_upwards [event, atSeat] with i good seated
  letI := (Y.V i).c.fuel.regular
  letI := (Y.V i).laws
  intro ν alt j hj l heq e K
  have hg : Nonempty (fr.Γ i) := by
    by_contra h
    rw [not_nonempty_iff] at h
    simpa using fr.law.total i
  exact good fr ν hg.some (tag i ν alt j hj l) (issue i ν alt j hj (Fin.cast heq l))
    (K.fix e (Amplitude.dyadic (m i)) tariff.G tariff.M₀ (PassiveWindows.allowance (δ / 100) Bc))
    (seated ν alt j hj l heq)

end
end SectionConjecture.LogBound.CatalogueLevels.PhysicalLayer
