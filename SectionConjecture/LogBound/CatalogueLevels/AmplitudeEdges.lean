import SectionConjecture.LogBound.SeedEstimates.DyadicEdges
import SectionConjecture.LogBound.CatalogueLevels.RetainedSeed

/-!
# One amplitude for the price list and all horizontal grid edges

Trcal 238–258 and trchoice 6–9. Impose the edge cost as a fixed-mode
readiness test. The retained rational pair and the region do not change.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.CatalogueLevels.PhysicalLayer

noncomputable section

open SAV AV SmallDivision Counterexample.Coordinates.Prepared
open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open Filter Topology Flags JointPlan Realization RowAssembly.Lists JointInputs RetainedTests
open CalibratedSides ThermalSamples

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

local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance : Digit := ⟨2, Nat.prime_two⟩

variable {a : RowAssembly.Lists r E D B t d R} {place : Reverse.Place p}
  {ha : r.Affine} {hc : a.Costs place} {z : Construction.Regime} {sel : ℕ → ℕ → ℕ → ℕ}
  {u : ((RowAssembly.Lists.design ha hc z).plan.experiments sel).s.Schedule}

local instance : Arena.Facts := Arena.Facts.holds

open ChosenModes SeedEstimates.HodgeState

variable {N l₀ : ℕ} (Y : PhysicalLayer u N l₀)

/-- Use the same mode in the outer tariff, every original readiness
test and the edge bounds. In the last test use the mode itself, so the
coefficient is the square of the actual amplitude. -/
theorem amplitude_edges {a₁ s₁ : ℝ} {ready : ℕ → ℚ → ℚ → ℕ → Prop}
    (v : (Register.retained u r.round).RetainedPair r.window.toBand Y.L ready a₁ s₁)
    {a₀ c₀ : ℝ} (ha₀ : 0 ≤ a₀) (M : Y.budget.Radii c₀) (T : Y.budget.ListAt a₀ c₀)
    (π : ℕ → Demand) :
    let P := Y.region ha₀ M T
    ∃ A : P.fields.E.calibration.Amplitudes,
      (∀ᶠ i in Y.L.toFilter, ∀ n ≤ A.m i, ready i (v.α i) (v.σ i) n) ∧
      (∀ᶠ i in Y.L.toFilter,
        Calibration.Usable (r := Register.schedule u r.round) P.fields.ok i (A.m i)) ∧
      (∀ᶠ i in Y.L.toFilter,
        Calibration.Usable (r := Register.schedule u r.round) (impose P π).fields.ok i (A.m i)) ∧
      Tendsto (fun i => Amplitude.dyadic (A.m i) * Real.log ((Register.retained u r.round).k i))
        Y.L.toFilter atTop ∧
      ∀ᶠ i in Y.L.toFilter, EdgeTest N (Vec.line Y.g.W i 0) (seedHeight u i) (A.m i) := by
  intro P
  let both := fun i α σ n => ready i α σ n ∧
    EdgeTest N (Vec.line Y.g.W i 0) (seedHeight u i) n
  let v' : (Register.retained u r.round).RetainedPair r.window.toBand Y.L both a₁ s₁ :=
    { v with modes := fun n => (v.modes n).and (edge_test Y.g.data.toCore n) }
  obtain ⟨A, tests, basic, imposed, large⟩ := Y.amplitude v' ha₀ M T π
  exact ⟨A, tests.mono fun i hi n hn => (hi n hn).1, basic, imposed, large,
    tests.mono fun i hi => (hi (A.m i) le_rfl).2⟩

end
end SectionConjecture.LogBound.CatalogueLevels.PhysicalLayer
