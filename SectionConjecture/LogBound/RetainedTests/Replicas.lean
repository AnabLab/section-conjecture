import SectionConjecture.LogBound.RetainedTests.Centres
import SectionConjecture.LogBound.JointPlan.Retained

/-!
# Simultaneous preparation of the retained replicas

Equation (21.1), §23.8 and addendum Proposition 16 as
corrected by A-1. The amplitude precedes the finite lists.
Fix the actual tests before taking any subsequence.
-/

namespace SectionConjecture.LogBound.RetainedTests

noncomputable section

open Filter Topology Flags Construction JointPlan Realization
variable {K : ℕ → ℕ} {α : ℝ} {W : ℕ → Prop} {band : Scales.Band}
  {x : Scales.Rounded K α W} {p h d : ℕ} [Fact p.Prime]
  {v : Design p band x h} {sel : ℕ → ℕ → ℕ → ℕ}
  {r : (v.plan.experiments sel).s.Schedule} {D : Lifts h d}
  {g : Calibration (Register.schedule r x)} {A : g.Amplitudes}
  {ok keep : ℕ → ℕ → Prop} {σ : ℝ}

/-- All replica tests at a fixed scale. The finite sets can
grow without bound from one scale to the next. -/
structure Checks (l : Filter ℕ) where
  valid : ℕ → Prop
  eligible : ∀ᶠ i in l, valid i
  I : ℕ → Type
  [small : ∀ i, Finite (I i)]
  ready : ∀ i, I i → ℕ → Prop
  late : ∀ᶠ i in l, ∀ a, ∀ᶠ m in atTop, ready i a m

attribute [local instance] Checks.small

/-- Impose all the tests at the successful replica on its
own fixed cloud, with the original phase and filter. -/
def useAt (A : g.Amplitudes) (T : Checks g.l) (i m : ℕ) : Prop :=
  T.valid i ∧ (∀ y, g.E i y / Amplitude.dyadic (A.m i) + Amplitude.dyadic (A.m i) ≤
      2 * Amplitude.dyadic (A.m i)) ∧ (r.result (i + 2)).success m ∧
    ∀ a, T.ready i a m

variable (T : Checks g.l)

/-- At each large eligible scale this works for every
sufficiently late successful replica. -/
theorem eventual :
    ∀ᶠ i in g.l, A.m i ≤ (Register.schedule r x).depth i →
      (∀ y, g.E i y / Amplitude.dyadic (A.m i) + Amplitude.dyadic (A.m i) ≤
        2 * Amplitude.dyadic (A.m i)) →
      ∀ᶠ m in atTop, (r.result (i + 2)).success m → useAt (r := r) A T i m := by
  filter_upwards [T.eligible, T.late] with i hi ht _ he
  filter_upwards [eventually_all.mpr ht] with m hm h
  exact ⟨hi, he, h, hm⟩

variable (D : Lifts h d)
  (data : ∀ i m, useAt (r := r) A T i m → v.Here sel r D i m σ)

/-- The labels include the varying successful replica.
Only the individual test lists within a replica are finite. -/
abbrev Labels (i : ℕ) :=
  Σ j : {m // useAt (r := r) A T i m}, (data i j.val j.property).C.Label

/-- The exact pre-rotation condition of (21.1). -/
def prepared (i : ℕ) (a : Labels T D data i) :=
  PreparedAt (data i a.1.val a.1.property).C v.regime
    (((Register.schedule r x).scale i ^ 2 : ℕ) : ℝ) a.2

variable {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]

/-- It remains to establish the boundary estimate along
converging centres. It uses one energy bound and amplitude
for all the varying labels, lifts and markings. -/
def choose
    (hu : ∀ᶠ i in g.l, Calibration.Usable (r := Register.schedule r x) ok i (A.m i))
    (hk : ∀ n, ∀ᶠ i in g.l, keep n i)
    {S : Set X} (hS : IsCompact S) (centre : ∀ i, Labels T D data i → X)
    (hc : ∀ i y, centre i y ∈ S)
    (hp : ∀ s, Sequence A ok keep s → ∀ y : ∀ i, Labels T D data (s i), ∀ z ∈ S,
      Tendsto (fun i => centre (s i) (y i)) atTop (𝓝 z) →
        ∀ᶠ i in atTop, prepared T D data (s i) (y i)) :
    Chosen v sel r D A σ where
  keep := useAt (r := r) A T
  late := eventual T
  data := data
  prep := along (P := prepared T D data) hu hk hS centre hc hp

end
end SectionConjecture.LogBound.RetainedTests
