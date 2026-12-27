import SectionConjecture.LogBound.MarkedCharts.LevelTorsors
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PuncturedLine

/-!
# Level torsors on a punctured line over a hall

Rows H2–H3 of the work list on #2098, for a dyadic system that is pulled back to a punctured
line. Let `C` be a punctured line over a hall `H₀`, and `C.W` the hall of its total space
(openai/math's `PuncturedLineData.W`). Its base point is the auxiliary section. Let
`X : ArithmeticSystem 2 H₁ n` be integral, and `f : Pass C.W H₁` a pass from the line to the
base of `X`. The pulled-back system `X.pull f` is integral (`Integral.pull`). Its monodromy at
the base point of `C.W` is `(h.pull f).onAnchorZ`, which is continuous. So the level torsors of
`LevelTorsors` exist over the coordinate ring `C.B` of the line, and the higher ones reduce to
the lower ones.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.MarkedCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open LevelTorsors

variable {n : Type} [Fintype n] [DecidableEq n] {H₀ H₁ : Hall} (C : Cage H₀)
  {X : ArithmeticSystem 2 H₁ n} (h : X.Integral) (f : Pass C.W H₁)

/-- (H2) The frame torsors over a punctured line of an integral dyadic system pulled back to it,
at its base point. -/
theorem exists_frameTorsor_pull (b : ℕ) :
    ∃ F : Torsor C.W.A (GL n (ZMod (2 ^ b))), IsFrameTorsor (h.pull f).onAnchorZ b F :=
  exists_frameTorsor _ (h.pull f).continuous_onAnchorZ b

/-- (H2–H3) For `1 ≤ b₀ ≤ b`, the frame torsors at levels `2 ^ b₀` and `2 ^ b` over a punctured
line exist, and the higher one reduces to the lower one. -/
theorem exists_reduces_pull {b₀ b : ℕ} (h0 : 1 ≤ b₀) (hb : b₀ ≤ b) :
    ∃ (F₀ : Torsor C.W.A (GL n (ZMod (2 ^ b₀)))) (F : Torsor C.W.A (GL n (ZMod (2 ^ b)))),
      IsFrameTorsor (h.pull f).onAnchorZ b₀ F₀ ∧ IsFrameTorsor (h.pull f).onAnchorZ b F ∧
        Reduces 2 F F₀ := by
  obtain ⟨F₀, hF₀⟩ := exists_frameTorsor_pull C h f b₀
  obtain ⟨F, hF⟩ := exists_frameTorsor_pull C h f b
  exact ⟨F₀, F, hF₀, hF, reduces_of_isFrameTorsor _ h0 hb hF hF₀⟩

end SectionConjecture.LogBound.MarkedCharts
