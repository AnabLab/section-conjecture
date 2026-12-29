import SectionConjecture.LogBound.TorusSelection.ScheduleFinite
import SectionConjecture.LogBound.TorusSelection.PanelTemplate

/-!
# Reserve the whole scalar panel on the finite schedule

Attach the powers before applying the common bounds. This fixes the
eligible tours, including their jet counts, before any labels are chosen.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusSelection.Coverage.ScheduleTemplates

open OAI.AlgebraicGeometry.ZilberPink Transport SeedEstimates

noncomputable section

variable (T : ScheduleTemplates) (a : T.Scalar → ℕ)

/-- Every scheduled source now books the frame of its full panel. -/
def onPanels : ScheduleTemplates :=
  { T with scalar := fun i => (T.scalar i).onPanel (a i) }

/-- The lower bound is imposed on the same route used at issue. -/
theorem panel_jets (i : T.Scalar) :
    max 1 CuspRoute.firstJets ≤ ((T.onPanels a).scalar i).tour.C :=
  (T.scalar i).onPanel_jets (a i)

/-- The original per-column bound on each named vector pays the
radius test on the entire input of its selected power. -/
theorem panel_used (i : T.Scalar) (b : TensorBand) (h : Fintype.card b.I.α = 2 * a i + 1) :
    ((T.onPanels a).scalar i).Used ((T.onPanels a).scalar i).tour b
      (T.scalar i).temp (T.scalar i).frame (T.scalar i).weight :=
  (T.scalar i).onPanel_used (a i) b h

end
end SectionConjecture.LogBound.TorusSelection.Coverage.ScheduleTemplates
