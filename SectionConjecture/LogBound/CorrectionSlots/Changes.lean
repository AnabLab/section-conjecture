import SectionConjecture.LogBound.CorrectionSlots.PointLetters
import SectionConjecture.LogBound.PhysicalRatios.Active

/-!
# The two corrections on the original physical layout

Pocode 148–193. Specialize only the added operations. Keep the
shared columns, relabelling and selected entries literally unchanged.
The same exponent bounds are inherited after collecting terms.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.MarkedWindows.PhysicalTape

noncomputable section

open OAI.NumberTheory.Transcendence Groups PadicSchanuel Encoding EncodingParameters
open RegisterMatch MvPolynomial Coding Coding.OutputJets PhysicalRatios Scales
open scoped Classical

variable {V : FI} {z : Parameters} {I : Type}
  {B : Band} {k : ℝ} {r r₁ r₂ : output V → ℝ}

theorem within_collapse {u : IntegerEncodingPolynomial (arity V)}
    (h : ∀ m ∈ u.support, Within B k r m) :
    ∀ m ∈ (collapse (pointLetters V) u).support, Within B k r m := by
  intro m hm
  obtain ⟨s, hs, rfl⟩ := collapse_support hm
  have hu : drop (pointLetters V) s .u = s .u := ite_eq_right ramp_out
  obtain ⟨hp, hK, hr⟩ := h s hs
  rw [Within, hu]
  refine ⟨hp, hK, fun i => le_trans ?_ (hr i)⟩
  exact Nat.cast_le.mpr (drop_le (pointLetters V) s (slot V i))

variable (T : PhysicalTape V z I)

/-- The point coordinates are used only in the shared columns. -/
def corrected : PhysicalTape V z I where
  coord := T.coord
  selected := T.selected
  shared := T.shared
  first i := collapse (pointLetters V) (T.first i)
  second i := collapse (pointLetters V) (T.second i)
  fixed := T.fixed
  addFirst i m hm := by
    obtain ⟨s, hs, rfl⟩ := collapse_support hm
    rw [drop_apply, ite_eq_right shutter_out]
    exact T.addFirst i s hs
  addSecond i m hm := by
    obtain ⟨s, hs, rfl⟩ := collapse_support hm
    rw [drop_apply, ite_eq_right shutter_out]
    exact T.addSecond i s hs

variable {T}

theorem Bounds.corrected (h : T.Bounds B k r r₁ r₂) :
    T.corrected.Bounds B k r r₁ r₂ :=
  ⟨h.shared, fun i => within_collapse (h.first i), fun i => within_collapse (h.second i)⟩

end
end SectionConjecture.LogBound.MarkedWindows.PhysicalTape
