import SectionConjecture.LogBound.BoundaryCosts.PaidGrades
import SectionConjecture.LogBound.CatalogueLevels.AmplitudeEdges
import SectionConjecture.LogBound.CatalogueLevels.VisitSlots

/-!
# One mode and one grid event at the original issued addresses

Trcal 114–189, 238–312 and trchoice 6–9. Choose the amplitude on the
original cloud and retain all the readiness tests. The finite list
determines both the pairing estimates and the prices on every later
wire. Intersect over the formats, even when the frame grows.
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

/-- The conclusion of the period estimate (#3843) on this layer's
own square, at the actual dyadic amplitudes. -/
def PeriodEstimate : Prop :=
  ∀ m : ℕ → ℕ, Tendsto (fun i => Amplitude.dyadic (m i)) Y.L.toFilter (𝓝 0) →
    (∀ᶠ i in Y.L.toFilter, EdgeTest N (Vec.line Y.g.W i 0) (seedHeight u i) (m i)) →
    ∀ rank holes : ℕ, ∀ D ε : ℝ,
      (∀ n ≤ rank, Y.rates.speed n + 1 ≤ D) → 0 < ε →
      ∀ᶠ i in Y.L.toFilter, ∀ b : TensorBand, Fintype.card b.n ≤ rank →
        ∀ A : Pairing b.n, A.L < N →
          PairingBounds b A (a := Y.thermalSeed i) (Vec.line Y.g.W i 0)
            D (ε * Amplitude.dyadic (m i)) holes

/-- Strengthen the common readiness test on this very grid. -/
def withEdges (common : ℕ → ℚ → ℚ → ℕ → Prop) (i : ℕ) (a s : ℚ) (m : ℕ) : Prop :=
  common i a s m ∧ EdgeTest N (Vec.line Y.g.W i 0) (seedHeight u i) m

/-- This is still an admissible readiness test before mode selection. -/
theorem withEdges_eventually {common : ℕ → ℚ → ℚ → ℕ → Prop} {a s : ℚ} {m : ℕ}
    (h : ∀ᶠ i in Y.L.toFilter, common i a s m) :
    ∀ᶠ i in Y.L.toFilter, Y.withEdges common i a s m :=
  h.and (edge_test Y.g.data.toCore m)

/-- The same price and pairing tolerance at every later request and
marking, with the height, speed and grid of the original layer. -/
def TourTests (D₀ H₀ u₀ t₀ C : ℝ) (m₀ n₀ C₀ : ℕ) (G₀ : ℝ) (M₀ : ℕ)
    (π : ℕ → Demand) (m : ℕ → ℕ) : Prop :=
    ∀ {Z : Type} [Finite Z] {F : Z → Type} [∀ z, Fintype (F z)] (ι : ∀ z, F z → Type)
      [∀ z b, DecidableEq (ι z b)] [∀ z b, Fintype (ι z b)]
      (count L M₁ rank N₀ Ddet : Z → ℕ) (depth : Z → ℝ) (J ε : ℝ)
      (bill : ∀ z, Budget (ι z) (count z) GridInputs.cap.width J
        (wireAmplitude (ι z) (count z) J GridInputs.cap) ε) (index : Z → ℕ),
      let cost := fun z => (bill z).wireCost (T := GridInputs.cap) le_rfl (L z) (depth z) (M₁ z)
      (∀ z, (cost z).demand = π (index z)) → (∀ z, M₀ ≤ M₁ z) →
      (∀ z n, n ≤ rank z → Y.rates.speed n + 1 ≤ depth z) →
      ∃ (err ρ : Z → ℝ) (H : ℝ), (∀ z, 0 < err z) ∧ (∀ z, 0 < ρ z) ∧
        (∀ z, depth z ≤ H) ∧
        (∀ z, let h := wireBound (ι z) (count z) J
              GridInputs.cap.width * (2 * h + GridInputs.cap.width) * (2 * √h * ρ z)
                ≤ ((cost z).e / 2) ^ 2) ∧
    ∀ {Tag : ∀ z, F z → Type} [∀ z b, Finite (Tag z b)]
      {T : ∀ z, (Σ b, Tag z b) → Type} [∀ z j, TopologicalSpace (T z j)]
      {P : ∀ z j, MarkedLines (T z j)}
      {β : ∀ z j, MarkedBlock (P z j) (ι z j.1)}
      (E : ∀ z j, ArchChart (β z j)) (s : ∀ z j, Set (T z j)),
      (∀ z j, (P z j).Punctured) → (∀ z j, (E z j).Plays N) →
      (∀ z j, IsCompact (s z j)) →
      ∃ V : ∀ z j, Set (T z j), (∀ z j, V z j ∈ 𝓝ˢ (s z j)) ∧
      ∀ᶠ i in Y.L.toFilter,
      ∀ {S : MarkedWires.Shape} (frame : JointPlan.Frame S (2 * f.π.a) d)
        (n : Request (2 * f.π.a) d → Bool → ℕ+)
        (entry : ∀ (ν : Request (2 * f.π.a) d) (j : Test),
          frame.Γ i → Fin (n ν (decide (j = .H))) → Z) ν j g b,
        let z := entry ν j g b
        let w := Vec.line Y.g.W i 0
        Paired.PricedEntry (ι z) (cost z) (Amplitude.dyadic (m i)) G₀
          (wireAmplitude (ι z) (count z) J GridInputs.cap)
          (J + GridInputs.cap.width) (err z) D₀ H₀ u₀ t₀ C m₀ n₀ C₀ (N₀ z)
          (Wire.formatRows (ι z) (Ddet z))
          (Y.thermalSeed i).c.fuel ∧
        ArchSlice.OnGrid (ι z) (count z) (a := Y.thermalSeed i) w J (cost z).e (ρ z)
          (Located (E z) (V z) H (seedHeight u i)) ∧
        AllGrades (ι z) (a := Y.thermalSeed i) w N (bill z).η ∧
        ∀ b : TensorBand, Fintype.card b.n ≤ rank z →
          ∀ A : Pairing b.n, A.L < N → PairingBounds b A (a := Y.thermalSeed i)
            w (depth z) (err z * Amplitude.dyadic (m i)) (N₀ z)

/-- Use the period estimate with exactly the tariff error on the
same grid. Only the finite set of formats enters the intersection. -/
theorem tour_tests {D₀ H₀ u₀ t₀ C G₀ : ℝ} {m₀ n₀ C₀ M₀ : ℕ}
    (price : OuterTariff D₀ H₀ u₀ t₀ C m₀ n₀ C₀ G₀ M₀)
    (period : Y.PeriodEstimate)
    {a₀ c₀ : ℝ} (ha₀ : 0 ≤ a₀) (M : Y.budget.Radii c₀) (list : Y.budget.ListAt a₀ c₀)
    (π : ℕ → Demand) (amp : (Y.region ha₀ M list).fields.E.calibration.Amplitudes)
    (imposed : ∀ᶠ i in Y.L.toFilter, Calibration.Usable (r := Register.schedule u r.round)
      (impose (Y.region ha₀ M list) π).fields.ok i (amp.m i))
    (edge : ∀ᶠ i in Y.L.toFilter, EdgeTest N (Vec.line Y.g.W i 0) (seedHeight u i) (amp.m i)) :
    Y.TourTests D₀ H₀ u₀ t₀ C m₀ n₀ C₀ G₀ M₀ π amp.m := by
  intro Z _ F _ ι _ _ count L M₁ rank N₀ Ddet depth J ε bill index cost matchPrice size speed
  obtain ⟨H, hH⟩ := (Set.finite_range (fun z => max (depth z) (wireBound (ι z) (count z) J))).bddAbove
  have bound z := hH (Set.mem_range_self z)
  obtain ⟨err, he, run⟩ := Y.visit_event price ha₀ M list π cost index matchPrice size
    ι count (fun z => wireAmplitude (ι z) (count z) J GridInputs.cap) (fun z => (bill z).η)
    (fun z => Wire.formatRows (ι z) (Ddet z)) N₀ J H (fun _ => Real.sqrt_nonneg _)
    (fun z => (bill z).ηpos) (fun z => (le_max_right ..).trans (bound z)) amp imposed
  choose ρ pos tiny using fun z =>
    distance_rate GridInputs.cap (wireBound (ι z) (count z) J) (cost z).positive
  refine ⟨err, ρ, H, he, pos, fun z => (le_max_left ..).trans (bound z), tiny, ?_⟩
  intro Tag _ T _ P β E s punctured plays compact
  obtain ⟨V, hv, paid⟩ := run E s punctured plays compact
  refine ⟨V, hv, ?_⟩
  have all := eventually_all.mpr fun z =>
    period amp.m amp.small edge (rank z) (N₀ z) (depth z) (err z) (speed z) (he z)
  have every := eventually_all.mpr fun z => paid (ρ z) (pos z)
  filter_upwards [all, every] with i ih ip S frame n entry ν j g b
  let z := entry ν j g b
  obtain ⟨tariff, onGrid, grades⟩ := ip z frame n entry ν j g b
  exact ⟨tariff, onGrid, grades, ih z⟩

/-- Choose one amplitude before the chart neighbourhoods and the
actual issued records. It works at all the original addresses and
embeddings, at the speed, jet bound and determinant of each format. -/
def PricedTours (D₀ H₀ u₀ t₀ C : ℝ) (m₀ n₀ C₀ : ℕ) (G₀ : ℝ) (M₀ : ℕ) : Prop :=
  ∀ {a₁ s₁ : ℝ} {ready : ℕ → ℚ → ℚ → ℕ → Prop}
    (v : (Register.retained u r.round).RetainedPair r.window.toBand Y.L ready a₁ s₁)
    {a₀ c₀ : ℝ} (ha₀ : 0 ≤ a₀) (M : Y.budget.Radii c₀) (list : Y.budget.ListAt a₀ c₀)
    (π : ℕ → Demand),
    let R := Y.region ha₀ M list
    ∃ amp : R.fields.E.calibration.Amplitudes,
      (∀ᶠ i in Y.L.toFilter, ∀ n ≤ amp.m i, ready i (v.α i) (v.σ i) n) ∧
      (∀ᶠ i in Y.L.toFilter,
        Calibration.Usable (r := Register.schedule u r.round) R.fields.ok i (amp.m i)) ∧
      (∀ᶠ i in Y.L.toFilter, Calibration.Usable (r := Register.schedule u r.round)
        (impose R π).fields.ok i (amp.m i)) ∧
      Tendsto (fun i => Amplitude.dyadic (amp.m i) * Real.log ((Register.retained u r.round).k i))
        Y.L.toFilter atTop ∧
      Y.TourTests D₀ H₀ u₀ t₀ C m₀ n₀ C₀ G₀ M₀ π amp.m

/-- The selector for arbitrary readiness tests. For a fixed passing
amplitude one can use `tour_tests` directly. -/
theorem priced_tours {D₀ H₀ u₀ t₀ C G₀ : ℝ} {m₀ n₀ C₀ M₀ : ℕ}
    (price : OuterTariff D₀ H₀ u₀ t₀ C m₀ n₀ C₀ G₀ M₀)
    (period : Y.PeriodEstimate) :
    Y.PricedTours D₀ H₀ u₀ t₀ C m₀ n₀ C₀ G₀ M₀ := by
  intro a₁ s₁ ready v a₀ c₀ ha₀ M list π R
  obtain ⟨amp, tests, basic, imposed, grow, edge⟩ := Y.amplitude_edges v ha₀ M list π
  exact ⟨amp, tests, basic, imposed, grow,
    Y.tour_tests price period ha₀ M list π amp imposed edge⟩

end
end SectionConjecture.LogBound.CatalogueLevels.PhysicalLayer
