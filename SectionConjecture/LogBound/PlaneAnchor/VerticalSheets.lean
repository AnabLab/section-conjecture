import SectionConjecture.LogBound.PlaneAnchor.LabelledCover
import SectionConjecture.LogBound.PlaneAnchor.VerticalRoots

/-!
# The two vertical coverings of a family of projected plane curves

The same derivative resultant controls the cover of each punctured line
and the cover over a path of tests. We only need continuity of each
fixed ordinate evaluation of the equation.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Comb

open OAI.NumberTheory.Transcendence Geo Betti
open OAI.AlgebraicGeometry.ZilberPink.Coefficients
open Matrix
open scoped unitInterval

namespace Vertical

variable {X n : Type} [TopologicalSpace X] {m d : ℕ} {c : ℝ}
  (V : Vertical X m d)

/-- The labelled tests for the resultant and plane equation. -/
abbrev Tests (c : ℝ) := Label m d c V.branch V.equation

/-- All sheets form a covering of the punctured affine line. -/
theorem on_line (q : V.Tests c) : IsCoveringMap q.project :=
  V.covering (fun z : q.Base => (q.val.1, q.abscissa z))
    (by unfold Label.abscissa; fun_prop) q.regular

/-- Use one covering for the full path of tests. -/
theorem on_path (s : C(I, V.Tests c)) : IsCoveringMap (Label.projection s) :=
  V.covering (fun z : Label.Lines s => ((s z.val.1).val.1, z.val.2))
    (by fun_prop) (fun z => z.property)

/-- Use restrictions of the marked basis to the punctured affine curves.
Path comparison requires only common classes over each interval. -/
theorem trials [SACoord X] [SASpace Set.univ X] [Fintype n] [DecidableEq n]
    (hD : SA Set.univ V.branch) (hF : SA Set.univ V.equation)
    (g : Growth X) (P : X → GL n ℂ)
    (readings : ∀ c : ℝ, 0 < c → c ≤ 1 →
      ∀ L : Label.Loops m d c V.branch V.equation,
      ∃ (v : ∀ q : V.Tests c, n → cohom ℂ q.Curve 1) (ind : ∀ q, LinearIndependent ℂ (v q)),
        (∀ s : C(I, V.Tests c), ∃ a : n → cohom ℂ (Label.Surface s) 1,
          ∀ t k, v (s t) k = (pull ℂ (Label.includeAt s t)).H 1 (a k)) ∧
        ∀ (w : TestWord m d) (k : n), ∃ N : ℕ,
          ∀ (q : V.Tests c) (u : (L.marked V.on_line v ind q).ClosedLift w),
            ‖∑ j, loopValue u.val (v q j) * (P q.val.1).val j k‖ ≤ g.base q.val.1 ^ N) :
    Nonempty (Trials g P) := by
  refine word_trials hD hF V.roots V.sheets g P ?_
  intro c hc hc'
  obtain ⟨L⟩ := Label.loops (m := m) (d := d) (c := c) (Δ := V.branch) (F := V.equation)
  obtain ⟨v, ind, move, bound⟩ := readings c hc hc' L
  refine ⟨L.marked V.on_line v ind, ?_, bound⟩
  rintro q r ⟨s⟩
  obtain ⟨a, ha⟩ := move s.toContinuousMap
  have h := L.same V.on_line v ind s.toContinuousMap (V.on_path _) a ha
  change (L.marked V.on_line v ind (s 0)).rows = (L.marked V.on_line v ind (s 1)).rows at h
  rwa [s.source, s.target] at h

end Vertical

end SectionConjecture.LogBound.PlaneAnchor.Comb
