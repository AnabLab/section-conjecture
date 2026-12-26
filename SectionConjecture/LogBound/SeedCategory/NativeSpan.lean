import SectionConjecture.LogBound.SeedCategory.Companion
import SectionConjecture.LogBound.SeedCategory.RootAgrees
import SectionConjecture.LogBound.SeedCategory.Stage
import SectionConjecture.LogBound.SeedCategory.FixedPin

/-!
# From a realization of the whole quotient to the abelian generator

For each jump context of the target, take common tests on the same
coordinate cover. The identity on this cover gives a jump context for
the source panel with the required low picks. After reading the three
maps, the target comparison records precisely the original tangent family.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedCategory

open OAI.AlgebraicGeometry.ZilberPink FlagGeneration FlagRealization
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Groups
open Period Availability Nonstandard Transport PlaneAnchor

variable [Tangent.Current]

/-- Native realization descends along the central inclusion, normalization
and abelian restriction on a common marked coordinate cover. -/
theorem native_span (X : SystemData) (hx : X.X.Good)
    {i j k : FI} {U : Panel 2 X.X.H i} {V : Panel 2 X.X.H j} {W : Panel 2 X.X.H k}
    (m : SpanMaps U V W X.X.V) (hu : Shaped U) (hw : Shaped W)
    (w d : j → ℤ) (ω : Form X.i j) (l : ℕ)
    (hv : (companion X V w d ω l).X.Good)
    (pin : DegreeEstimates.Native RealizableData (companion X V w d ω l).X) :
    DegreeEstimates.Native RealizableData X.X := by
  unfold DegreeEstimates.Native at pin ⊢
  eventually M =>
  intro _ _
  have r := ‡pin
  obtain ⟨a, h⟩ := @r inferInstance inferInstance
  refine ⟨a, ?_⟩
  intro S _ c g
  have := ‡indexWorld
  have := c.localComparison
  obtain ⟨p⟩ := c.pick
  obtain ⟨t, stage, th⟩ := ‡common_tests g (‡(limitedSize_fixed X hx)) (by transfer; exact hx)
  have b := ‡(companion_pin X V w d ω l hv) c g t a th h
  have z := ‡(span_pin X hx m hu hw w d hv.sound hv.W hv.F) p stage b
  exact ‡pass z (‡(root_agrees X hx) g t th)

end SectionConjecture.LogBound.SeedCategory
