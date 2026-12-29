import SectionConjecture.LogBound.BoundaryCosts.CommonVisits
import SectionConjecture.LogBound.CatalogueLevels.RetainedSeed

/-!
# Common calibration event on the original issued table

Trcal 114–189, 260–311 and trchoice 6–9. Apply the price, defect
and traversal tests on the actual thermal series of the physical
layer. The event precedes the choice of marked lift in every test.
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

/-- The gate scale on the original retained cloud. -/
abbrev thermalSeed (i : ℕ) : ThermalData (seedHeight u i) :=
  letI := (Y.V i).c.fuel.regular
  letI := (Y.V i).laws
  retained (Y.V i)

/-- No second grid is needed for the moving comparison. The marker
condition is the one at the origin of the original activated layer. -/
theorem visit_grid :
    GridBounds (HodgeState.sequence Y.thermalSeed
      (U := Y.L) (ThermalSamples.input u Y.V Y.free).Z.grows).K N Y.g.W := by
  have := StateSpace.TensorFacts.holds
  have := StateSpace.MaxwellConstruction.holds
  have := FullBand.Core.holds
  let Q := ThermalSamples.input u Y.V Y.free
  obtain ⟨a, ha⟩ := SeedGrid.actual Q.Z
  refine ⟨⟨Y.rates.speed, Y.g.data.toCore⟩, ?_⟩
  rw [(Y.g.marks a (SeedGrid.projection Q.Z ha)).marker_eq]
  exact Q.Z.B.step_mc GridInputs.cap

open PassiveWindows ProductDisks Schanuel.MovingFlags LimitStates

/-- At every issued address, including both choices of test population,
use the same price entry for the rim, the traversal and the defect.
Only the formats and chart types are fixed in advance. The full table
of lifts and markings can vary with the retained index. -/
def VisitEvent (D₀ H₀ u₀ t₀ C : ℝ) (m₀ n₀ C₀ : ℕ) (G₀ : ℝ) (M₀ : ℕ) : Prop :=
  ∀ {a₀ c₀ : ℝ} (ha₀ : 0 ≤ a₀) (M : Y.budget.Radii c₀) (list : Y.budget.ListAt a₀ c₀)
    (π : ℕ → Demand) {Z : Type} [Finite Z] (cost : Z → WireCost) (index : Z → ℕ)
    (_ : ∀ z, (cost z).demand = π (index z)) (_ : ∀ z, M₀ ≤ (cost z).M)
    {F : Z → Type} [∀ z, Fintype (F z)] (ι : ∀ z, F z → Type)
    [∀ z b, DecidableEq (ι z b)] [∀ z b, Fintype (ι z b)]
    (count : Z → ℕ) (A loss : Z → ℝ) (d₀ N₀ : Z → ℕ) (J H : ℝ)
    (_ : ∀ z, 0 ≤ A z) (_ : ∀ z, 0 < loss z)
    (_ : ∀ z, wireBound (ι z) (count z) J ≤ H)
    (amp : (Y.region ha₀ M list).fields.E.calibration.Amplitudes),
    (∀ᶠ i in Y.L.toFilter, Calibration.Usable (r := Register.schedule u r.round)
      (impose (Y.region ha₀ M list) π).fields.ok i (amp.m i)) →
    ∃ err : Z → ℝ, (∀ z, 0 < err z) ∧
    ∀ {Tag : ∀ z, F z → Type} [∀ z b, Finite (Tag z b)]
      {T : ∀ z, (Σ b, Tag z b) → Type} [∀ z j, TopologicalSpace (T z j)]
      {P : ∀ z j, MarkedLines (T z j)}
      {β : ∀ z j, MarkedBlock (P z j) (ι z j.1)}
      (E : ∀ z j, ArchChart (β z j)) (s : ∀ z j, Set (T z j)),
      (∀ z j, (P z j).Punctured) → (∀ z j, (E z j).Plays N) →
      (∀ z j, IsCompact (s z j)) →
      ∃ V : ∀ z j, Set (T z j), (∀ z j, V z j ∈ 𝓝ˢ (s z j)) ∧
      ∀ ρ > 0, ∀ᶠ i in Y.L.toFilter,
      ∀ {S : MarkedWires.Shape} (frame : JointPlan.Frame S (2 * f.π.a) d)
        (n : Request (2 * f.π.a) d → Bool → ℕ+)
        (entry : ∀ (ν : Request (2 * f.π.a) d) (j : Test),
          frame.Γ i → Fin (n ν (decide (j = .H))) → Z) ν j g b,
        let z := entry ν j g b
        let w := Vec.line Y.g.W i 0
        Paired.PricedEntry (ι z) (cost z) (Amplitude.dyadic (amp.m i)) G₀ (A z)
          (J + GridInputs.cap.width) (err z) D₀ H₀ u₀ t₀ C m₀ n₀ C₀ (N₀ z) (d₀ z)
          (Y.thermalSeed i).c.fuel ∧
        ArchSlice.OnGrid (ι z) (count z) (a := Y.thermalSeed i) w J (cost z).e ρ
          (Located (E z) (V z) H (seedHeight u i)) ∧
        AllGrades (ι z) (a := Y.thermalSeed i) w N (loss z)

/-- Apply `outer_tariff` on the original layer. Every actual address
can invoke `Paired.of_visits` on this one event, supplying the same
budget and the geometric data for that address. -/
theorem visit_event {D₀ H₀ u₀ t₀ C G₀ : ℝ} {m₀ n₀ C₀ M₀ : ℕ}
    (price : OuterTariff D₀ H₀ u₀ t₀ C m₀ n₀ C₀ G₀ M₀) :
    Y.VisitEvent D₀ H₀ u₀ t₀ C m₀ n₀ C₀ G₀ M₀ := by
  intro a₀ c₀ ha₀ M list π Z _ cost index hc hM F _ ι _ _ count A loss d₀ N₀ J H
    hA hl hH amp h
  obtain ⟨err, he, paid⟩ := price (Y.region ha₀ M list) π cost index hc hM ι A
    (fun _ => J + GridInputs.cap.width) d₀ N₀ hA amp h
  refine ⟨err, he, ?_⟩
  intro Tag _ T _ P β E s punctured plays compact
  obtain ⟨V, hv, test⟩ := common_visits (η := fun i => Amplitude.dyadic (amp.m i))
    (c := cost) (A := A) (err := err) (d := d₀) (N₀ := N₀) Y.visit_grid
    punctured plays compact hH hl paid
  refine ⟨V, hv, fun ρ hρ => ?_⟩
  filter_upwards [test ρ hρ] with i hi S frame n entry ν j g b
  exact hi (entry ν j g b)

end
end SectionConjecture.LogBound.CatalogueLevels.PhysicalLayer
