import SectionConjecture.LogBound.CatalogueLevels.PaidChartsField
import SectionConjecture.LogBound.LocalSplitting.TransportField

/-!
# The same chart test before the common and arc inputs

Trchoice 397–421 and trmean 316–323. The route test uses the
complete marking torsor. Both the common and the transported tape
use one field of coefficients, chosen before the input tuple.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.CatalogueLevels.PhysicalLayer.ChartField

open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds VolumeComparison Puiseux
open MarkedCharts MovingGates LocalSplitting.Receiver

variable {S : Bottom} (W : Coords S) {Z : Type} [Fintype Z]
    (f : Axes.Increments W Z) (E : IntermediateField ℚ qbar)

private theorem plug_id {J : Type} [Fintype J] {d : Axes J} (u : Axes.Inputs d E Z) :
    (u.transport (RingHom.id qbar)).plug f = u.plug f := by
  have hv : (u.transport (RingHom.id qbar)).val = u.val := by
    funext i
    ext e
    simp only [Axes.Inputs.transport, coeff_up, RingHom.id_apply]
  have eq : (u.transport (RingHom.id qbar)).subst = u.subst := by
    unfold Axes.Inputs.subst
    congr 1
  unfold Axes.Inputs.plug
  congr 1

/-- Apply the field bound of the receiver to the test of the exact
route. The two conclusions work for arbitrary target axes and all
choices of vertex markings, with no field change at the identity. -/
theorem of_transport {k R I : Type} [CommRing k] [CommRing R] [Algebra (MvPolynomial I k) R]
    {q : R →+* qbar} {η : I → Option Z} (l : Lift k q η) (π : S.A →+* R)
    (D : Control l.map (π ∘ W.u)) [FiniteDimensional ℚ E]
    (M : MarkedChart S) (r : Route S Unit) :
    ∃ t : ChartField, t.route = (r.field_test M W).choose ∧
      ∀ {J : Type} [Fintype J] {d : Axes J} (u : Axes.Inputs d E Z),
        (∀ j ∈ (u.plug (l.increments W π)).moved,
          ∀ a, ((u.plug (l.increments W π)).U j).coeff a ∈ t.E) ∧
        ∀ g : qbar →+* qbar,
          let s := (u.transport g).plug (l.increments W π)
          ∀ j ∈ s.moved, ∀ a, (s.U j).coeff a ∈ t.E := by
  obtain ⟨F, fin, cover⟩ := D.transport_field W l π E
  refine ⟨⟨(r.field_test M W).choose, F, fin⟩, rfl, ?_⟩
  intro J _ d u
  refine ⟨?_, cover u⟩
  have h := cover u (RingHom.id qbar)
  rwa [plug_id] at h

end SectionConjecture.LogBound.CatalogueLevels.PhysicalLayer.ChartField
