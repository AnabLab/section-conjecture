import SectionConjecture.LogBound.Active.Choice
import SectionConjecture.LogBound.Active.Prescribed
import SectionConjecture.LogBound.Flags.Calibration
import SectionConjecture.LogBound.Register.Labels

/-!
# The retained indices for the joint calculation

Theorem 19.1 (`thm:pair5`) and §23.8. The prescribed filter can
already concentrate on a subsequence of the arithmetic successes.
The grid selection and any further geometric calibration can use
exactly the same indices.
-/

open OAI.AlgebraicGeometry.ZilberPink
open Nonstandard Filter

namespace SectionConjecture.LogBound

noncomputable section

open Flags Active Active.Stage

variable {u v : ℕ → ℕ} {c : ℕ} {U : Ultrafilter (Stage u v c)}
variable {s : Survey} {r : s.Schedule}

/-- Restrict an existing calibration to the given indices. No change
of marking sets, energy or admissible depths is needed. -/
def Flags.Calibration.restrict (g : Calibration r) (hg : Tendsto Stage.world U.toFilter World.good)
    (hl : indices hg ≤ g.l) : Calibration r where
  l := indices hg
  nonempty := free hg
  large := large_indices hg
  Γ := g.Γ
  E := g.E
  small := fun ε hε => (g.small ε hε).filter_mono hl
  cap := g.cap
  retained := g.retained
  grows := g.grows.mono_left hl

namespace Register

open Scales

/-- Choose a scale threshold once. Retain any prescribed ordinary
ultrafilter above the successful schedule, including the choices of
the rational exponents with all necessary divisibilities. -/
theorem on_schedule :
    ∃ c : ℕ, 1 ≤ c ∧ ∀ {K : ℕ → ℕ} {α : ℝ} {P : ℕ → Prop}
      (x : Rounded K α P) {s : Survey} (r : s.Schedule)
      (L : Ultrafilter ℕ), L.toFilter ≤ atTop →
      let y := retained r x
      ∃ U : Ultrafilter (Stage y.k y.depth c), ∃ hg : Tendsto Stage.world U.toFilter World.good,
        indices hg = L.toFilter ∧ (∀ᶠ q in U.toFilter, Choices (M := q.world) y c q.i) := by
  obtain ⟨c, hc, h⟩ := lift_indices
  refine ⟨c, hc, ?_⟩
  intro K α P x s r L hL
  obtain ⟨U, hg, he⟩ := h (retained r x).increasing (retained r x).grows L hL
  exact ⟨U, hg, he, choices _ hg⟩

/-- If only a filter of valid calibrations is specified, refine it
before applying the preceding result. Choose the amplitudes only
after this refinement. The equality of the two filters in the
comparison is definitional for the restricted calibration. -/
theorem calibrated :
    ∃ c : ℕ, 1 ≤ c ∧ ∀ {K : ℕ → ℕ} {α : ℝ} {P : ℕ → Prop}
      (x : Rounded K α P) {s : Survey} (r : s.Schedule) (g : Calibration (schedule r x)),
      let y := retained r x
      ∃ U : Ultrafilter (Stage y.k y.depth c), ∃ hg : Tendsto Stage.world U.toFilter World.good,
        ∃ hl : indices hg ≤ g.l, (∀ᶠ q in U.toFilter, Choices (M := q.world) y c q.i) ∧
          Nonempty (g.restrict hg hl).Amplitudes := by
  obtain ⟨c, hc, h⟩ := on_schedule
  refine ⟨c, hc, ?_⟩
  intro K α P x s r g
  obtain ⟨U, hg, he, hq⟩ := h x r (Ultrafilter.of g.l) ((Ultrafilter.of_le _).trans g.large)
  have hl : indices hg ≤ g.l := he.le.trans (Ultrafilter.of_le _)
  exact ⟨U, hg, hl, hq, (g.restrict hg hl).amplitudes⟩

end Register
end
end SectionConjecture.LogBound
