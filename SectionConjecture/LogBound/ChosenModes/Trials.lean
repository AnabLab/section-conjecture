import SectionConjecture.LogBound.ChosenModes.Scalar
import SectionConjecture.LogBound.Simultaneous.Stage

/-!
# Using calibration on the original family of field tests

Section 23.8, addendum Statement 9 and erratum A-1.
The slow dyadic mode can serve a countable list of accuracy
requests simultaneously with all the field estimates.
-/

namespace SectionConjecture.LogBound.ChosenModes

noncomputable section

open SAV AV SmallDivision Counterexample.Coordinates.Prepared
open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open Filter Topology Flags JointPlan Realization RowAssembly.Lists JointInputs RetainedTests
open CalibratedSides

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
  {N l₀ : ℕ} {P : RegionData (Register.schedule u r.round) N l₀}
  {A : P.fields.E.calibration.Amplitudes} {H : Lifts (2 * f.π.a) d} {σ : ℝ}
  {π : ℕ → Demand}

/-- The short-register goal on the original trial family.
For each retained sequence one scale is enough. On that scale
the inner threshold can depend on all the selected data. -/
def Pass (T : P.Trials) (π : ℕ → Demand) (A : P.fields.E.calibration.Amplitudes)
    (H : Lifts (2 * f.π.a) d) (σ : ℝ) : Prop :=
  ∃ keep : ℕ → ℕ → Prop, (∀ n, ∀ᶠ i in P.fields.L.toFilter, keep n i) ∧
    ∀ s, Sequence A P.fields.ok keep s → Paid T A s → Balanced P π A s →
      ∃ j, ∀ᶠ m in atTop, Eligible T A (s j) m → Simultaneous.Good u H σ (s j) m

/-- Derive the required run and all its comparisons after the
additional scalar requests have been included. -/
theorem compile {T : P.Trials} (h : Pass T π A H σ)
    (hu : ∀ᶠ i in P.fields.L.toFilter,
      Calibration.Usable (r := Register.schedule u r.round) (impose P π).fields.ok i (A.m i)) :
    ∃ T' : (impose P π).Trials,
      ∃ v : JointInputs.Run (P := impose P π) u T' A H σ, v.Test := by
  obtain ⟨keep, hk, he⟩ := h
  refine Simultaneous.along (P := impose P π) T hu hk ?_
  intro s sq hp
  exact he s (sequence P π sq) hp (balanced P π sq)

end
end SectionConjecture.LogBound.ChosenModes
