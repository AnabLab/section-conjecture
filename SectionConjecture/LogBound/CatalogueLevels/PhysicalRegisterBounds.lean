import SectionConjecture.LogBound.CatalogueLevels.AdaptedCentres
import SectionConjecture.LogBound.JointPlan.Centres.OutputLogBounds

/-!
# Fixed output format on the retained physical layer

The finite index set is fixed before the lift population is chosen.
A single compact set can be the union of the two windows of marks.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.CatalogueLevels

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

local instance outputBoundsSpaceLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance outputBoundsDigit : Digit := ⟨2, Nat.prime_two⟩

variable {a : RowAssembly.Lists r E D B t d R} {place : Reverse.Place p}
  {ha : r.Affine} {hc : a.Costs place} {z : Construction.Regime} {sel : ℕ → ℕ → ℕ → ℕ}
  (u : ((RowAssembly.Lists.design ha hc z).plan.experiments sel).s.Schedule)

open PeriodBounds
local instance outputBoundsArena : Arena.Facts := Arena.Facts.holds

attribute [local instance] JointPlan.Frame.finite JointPlan.Frame.metric

open PassiveWindows ProductDisks

namespace PhysicalLayer

open JointPlan.Centres Groups MarkedWires


variable {u} {N l₀ : ℕ} (Y : PhysicalLayer u N l₀)

set_option maxHeartbeats 400000 in
/-- The eventual bounds hold simultaneously on the whole compact.
For a marked pass take logs x j to be the logarithm at the lifted x. -/
theorem eventually_factorial_inputs (V T W : FI) (R₀ : ℕ) (C : ℝ)
    {P : Type*} [TopologicalSpace P] {F : Set P} {logs : P → Fin (2 * f.π.a) → ℂ}
    (hF : IsCompact F) (hz : ContinuousOn logs F) :
    let n := (Register.retained u r.round).k
    let Z := FactorialColumns.systems V T W (2 * f.π.a) d R₀
    ∀ᶠ i in Y.L.toFilter, 2 ≤ n i ∧ Fintype.card (ListIndex Z.shape) ≤ (n i) ^ 1 ∧
      C + Real.pi ≤ (n i : ℝ) ∧ ∀ x ∈ F, ∀ j, ‖logs x j‖ ≤ (n i : ℝ) := by
  intro n Z
  exact eventually_output_inputs Z.shape C hF hz
    ((Register.retained u r.round).increasing.tendsto_atTop.mono_left Y.free)

end PhysicalLayer
end
end SectionConjecture.LogBound.CatalogueLevels
