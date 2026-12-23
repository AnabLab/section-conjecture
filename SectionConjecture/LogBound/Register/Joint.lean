import SectionConjecture.LogBound.Register.Complex
import SectionConjecture.LogBound.Register.Labels
import SectionConjecture.LogBound.Active.Choice

/-!
# The common register on an arithmetic schedule

Sections 14–17. Choose the ordinary filter once, before the register,
the common states and their weights. The two register properties
`Ranks.Pair` and `Ranks.Hot` use lengths of these very states.
-/

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence.PeriodBounds
open Nonstandard Grid ValuedLattice
open scoped Alphabet
open Filter Topology

namespace SectionConjecture.LogBound.Register

open Active Active.Stage Ranks

noncomputable section

open Flags Scales

/-- An absolute grid constant works on every arithmetic schedule.
The condition on the cardinality is the O(log k) bound in §16 for
the entire register. Grids at the retained scales and limits of actual
readings use the same outer ultrafilter. The inclusion, join and digit
identities of `CommonData` still require the algebraic presentation. -/
theorem joint :
    ∃ c : ℕ, 1 ≤ c ∧ ∀ {K : ℕ → ℕ} {α : ℝ} {P : ℕ → Prop}
      (u : Rounded K α P) {s : Survey} (r : s.Schedule), s.scale = u.k →
      let k := (retained r u).k
      let w := (schedule r u).scale
      ∃ U : Ultrafilter (Stage k (retained r u).depth c),
      ∃ hU : Tendsto Stage.world U.toFilter World.good,
        (∀ j, r.scale (j + 2) = k j ∧ k j = w j ^ 2) ∧
        (indices hU).NeBot ∧ indices hU ≤ atTop ∧
        (∀ᶠ q in U.toFilter, Choices (M := q.world) (retained r u) c q.i) ∧
        ∀ (A : ℕ → Type) [∀ j, AddCommGroup (A j)] [∀ j, Alphabet (A j)]
          (D : Ensemble (fun j => A (w j) × A (w j)) k (retained r u).depth c)
          (C : ℝ), (∀ᶠ j in indices hU, cost k (fun i => A (w i) × A (w i)) j ≤ C) →
          ∃ (m : Restrictions A → ℝ) (N : ℝ),
            Length m ∧ Nonempty (Pair m) ∧ Hot ((indices hU).map w) m ∧
            ∀ X, m X ∈ Set.Icc 0 N ∧
              Tendsto (reading D (both w X)) U.toFilter (𝓝 (m X)) := by
  obtain ⟨c, hc, h⟩ := Active.ultrafilter
  refine ⟨c, hc, ?_⟩
  intro K α P u s r hu
  obtain ⟨U, hU⟩ := h (retained r u).increasing (retained r u).grows
  refine ⟨U, hU, scales r u hu, Stage.free hU, large_indices hU,
    choices (retained r u) hU, ?_⟩
  intro A _ _ D C hC
  exact complex hU D (.of_forall fun j => (scales r u hu j).2) hC

end

end SectionConjecture.LogBound.Register
