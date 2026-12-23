import SectionConjecture.LogBound.JointPlan.Retained
import SectionConjecture.LogBound.JointPlan.Tables
import SectionConjecture.LogBound.Construction.Family

/-!
# Assemble one survey from the tests on the original draws

The shared lifts in Lemma 17.1 (`lem:table`) also index the
observations of Theorem 19.1 (`thm:pair5`). Only the latter
use the additional tolerance for a short register.
-/

namespace SectionConjecture.LogBound.JointPlan

noncomputable section

open Filter Topology Flags Realization Construction

variable {K : ℕ → ℕ} {α : ℝ} {W : ℕ → Prop} {band : Scales.Band}
  {x : Scales.Rounded K α W} {p h d R t : ℕ} [Fact p.Prime]
  {F : Bands} {ε δ σ : ℝ}


/-- Choose the two registers and the marked lifts just once.
The tables and the retained replicas refer to those same choices. -/
structure AtAmplitude (v : Design p band x h) (sel : ℕ → ℕ → ℕ → ℕ)
    (r : (v.plan.experiments sel).s.Schedule) (F : Bands) (ε : ℝ) (d R t : ℕ) (δ : ℝ)
    {g : Calibration (Register.schedule r x)} (A : g.Amplitudes) where
  wires : Wires F ε h d (Register.schedule r x).scale
  fit : wires.Fits (Register.retained r x).k g.l
  lifts : Lifts h d
  regular : lifts.Regular g.l
  tables : Tables wires lifts band (Register.retained r x).k (Register.retained r x).depth R t g.l
  pairs : wires.Short (Register.retained r x).k g.l → ∀ η : ℝ, 0 < η →
    Nonempty (Chosen v sel r lifts A (δ / 100 + η))

variable {v : Design p band x h} {sel : ℕ → ℕ → ℕ → ℕ}
  {r : (v.plan.experiments sel).s.Schedule} {g : Calibration (Register.schedule r x)}
  {A : g.Amplitudes}

/-- Compute the columns and the two comparisons on one family. -/
def AtAmplitude.family (a : AtAmplitude v sel r F ε d R t δ A) :
    Family p v.regime (Register.schedule r x) ((v.plan.experiments sel).retained r)
      F ε h d R t (Register.retained r x).k (Register.retained r x).depth δ A :=
  ⟨a.wires, a.fit, a.lifts, a.regular, a.tables.columns,
    fun hs η hη => (a.pairs hs η hη).map Chosen.replicas⟩

/-- The energy fields precede the choice of amplitude. Selection
only uses the arithmetic series of this design. -/
def Design.Scheduled (v : Design p band x h) (F : Bands) (ε : ℝ) (d R t : ℕ) (δ : ℝ) : Prop :=
  ∀ sel, v.plan.Selected sel →
    ∀ r : (v.plan.experiments sel).s.Schedule, ∃ b : Fields (Register.schedule r x),
    ∀ A : b.E.calibration.Amplitudes,
      (∀ᶠ i in b.L.toFilter,
        Calibration.Usable (r := Register.schedule r x) b.ok i (A.m i)) →
      Tendsto (fun i => Amplitude.dyadic (A.m i) * Real.log ((Register.retained r x).k i))
        b.L.toFilter atTop →
      Nonempty (AtAmplitude v sel r F ε d R t δ A)

/-- Assemble the blueprint using the costs charged before
selection and the tests on the resulting schedules. -/
def Design.Scheduled.blueprint (a : v.Scheduled F ε d R t δ) :
    Blueprint p band x F ε h d R t δ where
  z := v.regime
  P := v.plan
  arithmetic := v.arithmetic
  stages := by
    intro s hs u
    obtain ⟨b, hb⟩ := a s hs u
    exact ⟨b, fun B hu ht => (hb B hu ht).map AtAmplitude.family⟩

end
end SectionConjecture.LogBound.JointPlan
