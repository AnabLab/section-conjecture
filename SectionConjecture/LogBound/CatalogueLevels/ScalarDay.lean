import SectionConjecture.LogBound.CatalogueLevels.VisitSlots
import SectionConjecture.LogBound.SeedEstimates.ScalarTable

/-!
# Scalar payments on the retained thermal series

Trchoice 6–28, 89–104 and 397–421. Select the layer and the demand
list before the amplitude. The field can depend on the finite table
at the current index and must work at every measured embedding.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.CatalogueLevels.PhysicalLayer

open Filter Topology OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds
open OAI.AlgebraicGeometry.ZilberPink Transport Adapter GridEstimates
open Transport.Port (arch)
open Flags RetainedTests ScheduleFields Frame Frame.Budget Amplitude
open JointInputs ChosenModes CalibratedSides Construction SeedEstimates
open scoped Grid

local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance : Arena.Facts := Arena.Facts.holds

variable {Z : Type}

/-- Eligible tables include every finite subset of coefficients at
the current index. One field is chosen for all the tests of that table. -/
def ScalarDay (w : Regime) (bound : ℝ) (bill : Z → WireCost)
    {k : ℝ} (Y : ThermalData k) (η : ℝ) (δ : Z → ℝ) : Prop :=
  (∀ z, (bill z).Paid Y.c.fuel η (δ z)) ∧
  ∀ {L : Type} [Finite L] (p : L → Pool) (o : L → Extras) (t : Finset qbar),
    ∃ F : IntermediateField ℚ qbar, NumberField F ∧
      ∀ {K : Type} [Field K] (φ : K →+* qbar), (F : Set qbar) ⊆ Set.range φ →
        (t : Set qbar) ⊆ Set.range φ ∧
        ∃ b : ∀ l, BranchData (p l) (o l) φ,
          ∀ (l : L) (z : Z) (n : ℕ) (σ : qbar →+* ℂ) (β : ℝ),
            branchBound w.C (p l).tax n ≤ (bill z).M → β ≤ w.βmax →
            (p l).w.s (arch σ) ≤ bound * k ^ (β - η) →
            (p l).TestedData (o l) n k η σ φ
              ((b l).branch (pitch k w.C β)) (bill z).M

open SAV AV SmallDivision Counterexample.Coordinates.Prepared
open OAI.NumberTheory.Transcendence.PeriodBounds.ExactCosts
open JointPlan Realization RowAssembly.Lists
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

variable {a : RowAssembly.Lists r E D B t d R} {place : Reverse.Place p}
  {ha : r.Affine} {hc : a.Costs place} {z : Construction.Regime} {sel : ℕ → ℕ → ℕ → ℕ}
  {u : ((RowAssembly.Lists.design ha hc z).plan.experiments sel).s.Schedule}

variable {N l₀ : ℕ} (Y : PhysicalLayer u N l₀)

/-- Use the scalar invoice numbers on the very amplitude supplied to
the moving tests. The height in the branch is the retained square. -/
theorem scalar_day [Finite Z] (π : ℕ → Demand) (bill : Z → WireCost) (j : Z → ℕ)
    (same : ∀ x, (bill x).demand = π (j x))
    {a₀ c₀ : ℝ} (ha₀ : 0 ≤ a₀) (M : Y.budget.Radii c₀) (T : Y.budget.ListAt a₀ c₀)
    (A : (Y.region ha₀ M T).fields.E.calibration.Amplitudes)
    (usable : ∀ᶠ i in Y.L.toFilter, Calibration.Usable (r := Register.schedule u r.round)
      (impose (Y.region ha₀ M T) π).fields.ok i (A.m i))
    (growth : Tendsto (fun i => dyadic (A.m i) * Real.log ((Register.retained u r.round).k i))
      Y.L.toFilter atTop) (bound : ℝ) :
    ∃ δ : Z → ℝ, (∀ x, 0 < δ x) ∧ ∀ᶠ i in Y.L.toFilter,
      ScalarDay z bound bill (Y.thermalSeed i) (dyadic (A.m i)) δ := by
  apply WireCost.scalarTable (Y.region ha₀ M T) π bill j z bound same A usable
  exact growth.congr fun i => by rw [Register.square u r.round i]; rfl

end SectionConjecture.LogBound.CatalogueLevels.PhysicalLayer
