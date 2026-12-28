import SectionConjecture.LogBound.MarkedCharts.HallFrames
import SectionConjecture.LogBound.LegendreBlock.Joint

/-!
# Placements over a discrete base

A family of points `π : T → H.Pt` of a hall, over a discrete space `T`, carries a cover of the
punctured lines of a cage `C` at these points with a placement: the pullback of the universal
family `HallFrames.lines C` with its placement `HallFrames.canonical`. Used for the markings of
the seed data of doubt 13 (#3672, comment 8137661457).
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.MarkedCharts.HallFrames

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds

/-- **Placements over a discrete base.** For a cage `C` over a hall `H` and points `π t` of `H`
indexed by a discrete space `T`, there are marked punctured lines over `T` with a placement of
`C` at the points `π t`: the punctured line at `t` is the complement of the values of the holes
of `C` at `π t`, its auxiliary point is the value of the auxiliary section, and the marks map
continuously to the marks of the total space of `C` over the points of the lines. -/
theorem Placement.exists_of_discrete {H : Hall} (C : Cage H) {T : Type} [TopologicalSpace T]
    [DiscreteTopology T] (π : T → H.Pt) :
    ∃ P : MarkedLines T, Nonempty (Placement C P (fun t => (π t).toRingHom)) := by
  have hπ : Continuous π := continuous_of_discreteTopology
  let dom : TopologicalSpace.Opens (T × ℂ) :=
    ⟨{p | (π p.1, p.2) ∈ C.region}, C.isOpen_region.preimage (by fun_prop)⟩
  let b : C(dom, C.W.Pt) := ⟨fun p => C.pt (π p.1.1) p.1.2 p.2, by fun_prop⟩
  exact ⟨{ dom := dom
           aux t := π t C.aux
           aux_cont := continuous_of_discreteTopology
           aux_mem t := (lines C).aux_mem (π t)
           Y := LegendreBlock.Joint.Space (H := fun _ : Unit => C.W) fun _ => b
           loc := LegendreBlock.Joint.loc _
           cover := LegendreBlock.Joint.covering _
           surj := LegendreBlock.Joint.surjective _ },
    ⟨{ cont _ := continuous_of_discreteTopology
       mem _ _ := ⟨fun h i => h i i.property, fun h i hi => h ⟨i, hi⟩⟩
       aux _ := rfl
       mark := LegendreBlock.Joint.mark _ ()
       base y r := (congrArg (· (algebraMap H.A C.B r)) (y.prop ())).trans
         (DFunLike.congr_fun (C.ptBase _ _ y.val.1.2) r)
       val y := (congrArg (· C.w) (y.prop ())).trans (C.ptW _ _ y.val.1.2) }⟩⟩

end SectionConjecture.LogBound.MarkedCharts.HallFrames
