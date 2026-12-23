import SectionConjecture.LogBound.JointInputs.Signals
import SectionConjecture.LogBound.RowAssembly.Retain
import SectionConjecture.LogBound.JointPlan.Assembly

/-!
# The arithmetic and geometric list on the same replica

Theorem 19.1 (`thm:pair5`), §23.8 and erratum A-1. Test each
varying label and replica after taking the marked arithmetic
outcome. The boundary and the operand readings use one book.
-/

namespace SectionConjecture.LogBound.JointInputs

noncomputable section

open SAV AV SmallDivision Counterexample.Coordinates.Prepared
open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open Filter Topology Flags JointPlan Realization RetainedTests RowAssembly.Lists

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

local instance : Digit := ⟨2, Nat.prime_two⟩

variable {a : RowAssembly.Lists r E D B t d R} {place : Reverse.Place p}
  {ha : r.Affine} {hc : a.Costs place} {z : Construction.Regime} {sel : ℕ → ℕ → ℕ → ℕ}
  {u : ((RowAssembly.Lists.design ha hc z).plan.experiments sel).s.Schedule}
  {N l₀ : ℕ} {P : RegionData (Register.schedule u r.round) N l₀}
  {A : P.fields.E.calibration.Amplitudes} {H : Lifts (2 * f.π.a) d} {σ : ℝ}

/-- All the realized lists before using a subsequence or selecting
a rotation. The levels, depths and thinning are retained verbatim. -/
structure Run (u : ((RowAssembly.Lists.design ha hc z).plan.experiments sel).s.Schedule)
    {P : RegionData (Register.schedule u r.round) N l₀} (T : P.Trials)
    (A : P.fields.E.calibration.Amplitudes) (H : Lifts (2 * f.π.a) d) (σ : ℝ) where
  sample : ∀ i m, Eligible T A i m →
    Replica place (retained u i).reports (thin u i) (result u i) m H i σ z
      (((Register.schedule u r.round).scale i ^ 2 : ℕ) : ℝ)

namespace Run

variable {T : P.Trials} (v : Run u T A H σ)

/-- The charged comparison before rotation retains exactly
the given phase, labels and list of marked lifts. -/
def data (i m : ℕ) (h : Eligible T A i m) :
    (RowAssembly.Lists.design ha hc z).Here sel u H i m σ :=
  (v.sample i m h).observations

/-- A varying replica followed by a label on its own finite list. -/
abbrev Tag (i : ℕ) :=
  Σ j : {m // Eligible T A i m}, (v.sample i j.val j.property).book.list.Label

/-- Separate estimates for the two factors in the actual chart. -/
def Fits (i : ℕ) (j : v.Tag i) : Prop :=
  (v.sample i j.1.val j.1.property).book.Fits j.2

/-- The testing condition at converging centres. There is no
requirement of convergence on the entire original sequence, or of
uniformity in the number of labels. -/
def Test : Prop :=
  ∃ keep : ℕ → ℕ → Prop, (∀ n, ∀ᶠ i in P.fields.L.toFilter, keep n i) ∧
    ∃ (X : Type) (_ : MetricSpace X) (S : Set X), IsCompact S ∧
    ∃ centre : ∀ i, v.Tag i → X, (∀ i y, centre i y ∈ S) ∧
      ∀ s, Sequence A P.fields.ok keep s → Paid T A s →
        ∀ y : ∀ i, v.Tag (s i), ∀ w ∈ S,
          Tendsto (fun i => centre (s i) (y i)) atTop (𝓝 w) →
            ∀ᶠ i in atTop, v.Fits (s i) (y i)

/-- The scalar eligibility and the field test give the same
charged observations for all indices of the retained schedule.
Only the proof of preparation passes to a subsequence. -/
theorem chosen (h : v.Test)
    (hu : ∀ᶠ i in P.fields.L.toFilter,
      Calibration.Usable (r := Register.schedule u r.round) P.fields.ok i (A.m i)) :
    Nonempty (Chosen (RowAssembly.Lists.design ha hc z) sel u H A σ) := by
  obtain ⟨keep, hk, X, dm, S, hs, centre, hc₀, ht⟩ := h
  refine ⟨RetainedTests.choose (g := P.fields.E.calibration) (A := A) (r := u)
    (ok := P.fields.ok) (T := T.checks A.m) (D := H) (data := v.data) hu hk hs centre hc₀ ?_⟩
  intro s sq y w hw hlim
  filter_upwards [ht s sq (pay T sq) y w hw hlim] with i hi
  exact (v.sample (s i) (y i).1.val (y i).1.property).prepared hi

end Run

end
end SectionConjecture.LogBound.JointInputs
