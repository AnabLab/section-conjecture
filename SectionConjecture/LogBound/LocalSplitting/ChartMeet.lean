import SectionConjecture.LogBound.LocalSplitting.PairPatch

/-!
# Restricting one origin chart inside another

Trperiod 981–1013. Keep the ordinary chart and the chart of the
independent perturbation separate. On a principal neighbourhood of
zero the two readings agree as group points, and the change of
chart is étale.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.LocalSplitting.Receiver

open AlgebraicGeometry CategoryTheory SAV AV Vertical.Family TorusCharts Division

variable {k : Type} [Field k] {G : AbVar k}

/-- Intersect the two charts near zero by shrinking the first one.
The open immersion into the second chart allows its formal coordinates
to be restricted to this principal neighbourhood. -/
theorem exists_chart_meet (O O' : OriginChart G) :
    ∃ (f : O.R) (hf : O.origin f ≠ 0) (i : O'.R →ₐ[k] Localization.Away f),
      G.map i (chartPoint O') =
        G.map (IsScalarTower.toAlgHom k O.R (Localization.Away f)) (chartPoint O) ∧
      (Fractions.lift f O.origin (isUnit_iff_ne_zero.mpr hf)).comp i = O'.origin ∧
      IsOpenImmersion (Sp.map i.toRingHom) ∧ i.toRingHom.Etale := by
  obtain ⟨f, hf, i, hi⟩ := in_chart (C := O'.toChart) (chartPoint O) O.origin O'.origin
    (O.point_origin.trans O'.point_origin.symm)
  change G.map i (chartPoint O') = _ at hi
  have he : Sp.map i.toRingHom ≫ O'.inclusion.left =
      Sp.map (algebraMap O.R (Localization.Away f)) ≫ O.inclusion.left :=
    congrArg (fun x => (Additive.toMul x).left) hi
  have : IsOpenImmersion (Sp.map i.toRingHom ≫ O'.inclusion.left) := by
    rw [he]
    unfold Sp.map
    infer_instance
  have ho := IsOpenImmersion.of_comp (Sp.map i.toRingHom) O'.inclusion.left
  refine ⟨f, hf, i, hi, ?_, ho, ?_⟩
  · apply O'.toChart.point_injective
    change G.map _ (chartPoint O') = G.map O'.origin (chartPoint O')
    rw [G.map_comp, hi, ← G.map_comp, Fractions.lift_comp]
    exact O.point_origin.trans O'.point_origin.symm
  · have h : Etale (Sp.map i.toRingHom) ↔ i.toRingHom.Etale :=
      HasRingHomProperty.Spec_iff (P := @Etale)
    exact h.mp inferInstance

end SectionConjecture.LogBound.LocalSplitting.Receiver
