import SectionConjecture.LogBound.MarkedCharts.VertexPass

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open scoped Classical

/-- At an ordinary vertex extend the given point of the finite room
to the localized room. Its restriction to the frame torsor is a point
over the specified centre of the punctured line. -/
theorem ordinary_point {A G : Type} [CommRing A] [Group G]
    {C : PuncturedLineData A} {c : A} {F : Torsor C.B G} {e : ℕ+}
    (r : Room c F e) {b : A →+* qbar} (hc : Clear C c b) (h : c ∉ C.holes)
    (δ₀ : r.E →+* qbar) (hδ : r.Over b δ₀) :
    ∃ t : r.M →+* qbar, (∀ x, t (algebraMap r.E r.M x) = δ₀ x) ∧
      (t.comp r.take).comp (algebraMap C.B F.A) =
        C.ptHom b (b c) (fun i hi => isUnit_iff_ne_zero.mpr
          (sub_ne_zero.mpr (hc i hi (fun eq => h (eq.symm ▸ hi))))) := by
  obtain ⟨t, ht, hbase, hline⟩ := r.pass b 0 h.elim δ₀ hδ
  refine ⟨t, ht, C.hom_ext (fun x => ?_) ?_⟩
  · rw [RingHom.comp_apply, RingHom.comp_apply, hbase, C.ptHom_base]
  · rw [RingHom.comp_apply, RingHom.comp_apply, hline, C.ptHom_w, zero_pow e.pos.ne', add_zero]

end SectionConjecture.LogBound.TraceCharts
