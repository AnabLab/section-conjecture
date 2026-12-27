import SectionConjecture.Ported.OAI.FullRoom

/-!
# Reading the punctured part of a healed room

Trmark 155–174 and 187–220. Apply the full cusp construction with
the proved root law and retain both fullness and the punctured lifting property.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.RootedSweep.RoomCap

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open HodgeBounds PuiseuxBounds

variable {A G : Type} [CommRing A] [Group G] {C : PuncturedLineData A}
    {c : A} {e : ℕ+} {F : Torsor C.B G}

/-- The punctured lifting property used by the ordered cap. -/
abbrev Reads (r : Room c F e) : Prop := TraceCharts.FullRoom.Reads r

variable [Algebra ℚ A] [Algebra.Smooth ℚ A] [Finite G]

/-- Kill the inertia at this cusp with the actual prescribed root order.
The resulting room retains every frame on the punctured base. -/
theorem healed_reads (h : c ∈ C.holes) (F : Torsor C.B G)
    (pitch : Pitch C c G e) : ∃ r : Room c F e, TraceCharts.FullRoom r ∧ Reads r := by
  let : Puiseux.RootLaw := MarkedCharts.rootLaw
  exact TraceCharts.full_cusp_room_exists h F pitch

end SectionConjecture.LogBound.SeedEstimates.RootedSweep.RoomCap
