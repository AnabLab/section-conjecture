import SectionConjecture.LogBound.JointInputs.Fields
import SectionConjecture.LogBound.JointInputs.Replica

/-!
# Uniform leakage on the successful replicas

Section 23.8, (21.1), [A, H.9] and erratum A-1.
Require only the initial scalar conditions, the finite tests
and the original success bit at the replica. The uniform
bound refers to exactly that replica, with its own exponent.
-/

namespace SectionConjecture.LogBound.JointInputs

noncomputable section

open Filter Topology Flags Construction JointPlan Realization
open OAI.NumberTheory.Transcendence
open PeriodBounds LimitStates Schanuel.MovingFlags
open RetainedTests ScheduleFields Frame Frame.Budget

local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance : Arena.Facts := Arena.Facts.holds
local instance : Digit := ⟨2, Nat.prime_two⟩

open HodgeBounds HodgeBounds.Lift Amplitude

variable {K : ℕ → ℕ} {α : ℝ} {W : ℕ → Prop} {band : Scales.Band}
  {x : Scales.Rounded K α W} {p h N l : ℕ} [Fact p.Prime]
  {v : Design p band x h} {sel : ℕ → ℕ → ℕ → ℕ}
  {r : (v.plan.experiments sel).s.Schedule}
  {u : RegionData (Register.schedule r x) N l} {A : u.fields.E.calibration.Amplitudes}

/-- The indices where all tests hold, using a single chosen mode
on every trial. -/
def Eligible (T : u.Trials) (A : u.fields.E.calibration.Amplitudes) (i m : ℕ) : Prop :=
  useAt (r := r) A (T.checks A.m) i m

/-- Smallness of the actual normalized leak over all the listed
fields. A bound uniform in m can be used before choosing a label. -/
def Paid (T : u.Trials) (A : u.fields.E.calibration.Amplitudes) (s : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ m, Eligible T A (s k) m →
    ∀ (hi : T.T.valid (s k)) (j : T.I (s k)) (b ℓ : ℝ),
      Receipt u.h.M (((Register.schedule r x).scale (s k) ^ 2 : ℕ) : ℝ)
        (dyadic (A.m (s k))) m b ℓ ((T.trial (s k) hi j).J m) →
        |ℓ / signal (((Register.schedule r x).scale (s k) ^ 2 : ℕ) : ℝ) m| < ε

/-- Uniformity applies on each eligible sequence, using the original
field list for the exponent and the original fee at the replica. -/
theorem pay (T : u.Trials) {keep : ℕ → ℕ → Prop} {s : ℕ → ℕ}
    (sq : Sequence A u.fields.ok keep s) : Paid T A s := by
  intro ε he
  filter_upwards [T.late (ha := u.area) (L := u.tests) sq he] with k hk m hm hi j b ℓ hr
  have h := hk hi m hm.2.2.2 j b ℓ
  rw [show (u.g.frame.Z.fuel (s k)).k =
    (((Register.schedule r x).scale (s k) ^ 2 : ℕ) : ℝ) from u.scale _] at h
  exact h hr

end
end SectionConjecture.LogBound.JointInputs
