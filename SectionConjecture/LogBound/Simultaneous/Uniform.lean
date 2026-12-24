import SectionConjecture.LogBound.Simultaneous.Refinement
import SectionConjecture.LogBound.JointInputs.Signals

/-!
# Replica thresholds along selected scales

Theorem 19.1, §23.8 and erratum A-1. The energy paid on the
chosen sequence is uniform over trials and eligible replicas.
The existence of a preparation can have its own threshold
at each of these scales.
-/

namespace SectionConjecture.LogBound.Simultaneous

noncomputable section

open Filter Topology Flags Construction JointPlan Realization
open OAI.NumberTheory.Transcendence
open PeriodBounds LimitStates Schanuel.MovingFlags
open JointInputs RetainedTests ScheduleFields Frame Frame.Budget

local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance : Arena.Facts := Arena.Facts.holds
local instance : Digit := ⟨2, Nat.prime_two⟩

open HodgeBounds HodgeBounds.Lift Amplitude

variable {K : ℕ → ℕ} {α : ℝ} {W : ℕ → Prop} {band : Scales.Band}
  {x : Scales.Rounded K α W} {p h N l : ℕ} [Fact p.Prime]
  {v : Design p band x h} {sel : ℕ → ℕ → ℕ → ℕ}
  {r : (v.plan.experiments sel).s.Schedule}
  {u : RegionData (Register.schedule r x) N l} {A : u.fields.E.calibration.Amplitudes}

variable (T : u.Trials) {P : ℕ → ℕ → Prop}

/-- A two-step threshold can always be imposed by the existing
finite test mechanism, at the original amplitude. Every success
continues to be a success for the underlying transport tests. -/
theorem impose (h : ∀ᶠ i in u.fields.L.toFilter, ∀ᶠ m in atTop,
    Eligible T A i m → P i m) :
    ∃ T' : u.Trials, ∀ i m, Eligible T' A i m → Eligible T A i m ∧ P i m := by
  refine ⟨tighten T h, ?_⟩
  intro i m h'
  obtain ⟨ho, hp⟩ := (ready_iff T h A.m i m).mp h'.2.2.2
  have h₀ : Eligible T A i m := ⟨h'.1, h'.2.1, h'.2.2.1, ho⟩
  exact ⟨h₀, hp h₀⟩

/-- The order of the two thresholds in §23.8. It suffices to
find one scale with the desired replica threshold on every
sequence retaining the tests and the one amplitude. No bound
on this threshold as the scale grows is required. -/
theorem uniform {keep : ℕ → ℕ → Prop}
    (hu : ∀ᶠ i in u.fields.L.toFilter,
      Calibration.Usable (r := Register.schedule r x) u.fields.ok i (A.m i))
    (hk : ∀ a, ∀ᶠ i in u.fields.L.toFilter, keep a i)
    (hp : ∀ s, Sequence A u.fields.ok keep s → Paid T A s →
      ∃ j, ∀ᶠ m in atTop, Eligible T A (s j) m → P (s j) m) :
    ∀ᶠ i in u.fields.L.toFilter, ∀ᶠ m in atTop, Eligible T A i m → P i m := by
  by_contra h
  have he a := (A.ready a).and (hu.and (hk a))
  obtain ⟨s, hs, bad, good⟩ := Markings.extract_retained u.fields.E.large he
    (not_eventually.mp h)
  have hsq : Sequence A u.fields.ok keep s :=
    ⟨hs, fun i => (good i i le_rfl).1, fun i => (good i i le_rfl).2.1,
      fun i a ha => (good i a ha).2.2⟩
  obtain ⟨j, hj⟩ := hp s hsq (pay T hsq)
  exact bad j hj

end
end SectionConjecture.LogBound.Simultaneous
