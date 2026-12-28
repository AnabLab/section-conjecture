import SectionConjecture.LogBound.LocalSplitting.ReceiverBounds
import SectionConjecture.LogBound.TraceCharts.TransportReading
import Mathlib.FieldTheory.Normal.Closure

/-!
# One coefficient field before transport of a receiver

Trchoice 397–421 and trmean 316–323. At an expansion centre the
inverse chart is fixed. The same field should work for all transported
input tuples over the given field, before the embedding is measured.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.LocalSplitting.Receiver.Control

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux
open PeriodBounds HodgeBounds MarkedCharts MovingGates

variable {S : Bottom} (W : Coords S) {k R I Z : Type}
    [CommRing k] [CommRing R] [Algebra (MvPolynomial I k) R] [Fintype Z]
    {q : R →+* qbar} {η : I → Option Z} (l : Lift k q η) (π : S.A →+* R)
    (D : Control l.map (π ∘ W.u))

include D in
/-- Cover the full moved series for every transport, including the
identity. Only the chart and input field precede the choice of F. -/
theorem transport_field (E : IntermediateField ℚ qbar) [FiniteDimensional ℚ E] :
    ∃ F : IntermediateField ℚ qbar, FiniteDimensional ℚ F ∧
      ∀ {J : Type} [Fintype J] {d : Axes J} (u : Axes.Inputs d E Z) (g : qbar →+* qbar),
        let s := (u.transport g).plug (l.increments W π)
        ∀ j ∈ s.moved, ∀ a, (s.U j).coeff a ∈ F := by
  have := D.finite
  refine ⟨IntermediateField.normalClosure ℚ E qbar ⊔ D.field, inferInstance, ?_⟩
  intro J _ d u g s
  apply d.change_field (l.increments W π) (u.transport g).subst rfl (Finset.Subset.refl _)
  · intro j hj a
    obtain ⟨i, e⟩ := D.contains_increment W l π j hj
    rw [← e]
    exact (le_sup_right : D.field ≤ IntermediateField.normalClosure ℚ E qbar ⊔ D.field)
      (D.in_field i a)
  · intro j _ a
    have hE : E.map g.toRatAlgHom ≤ IntermediateField.normalClosure ℚ E qbar := by
      rw [IntermediateField.normalClosure_def']
      exact le_iSup (fun f : qbar →ₐ[ℚ] qbar => E.map f) g.toRatAlgHom
    exact (le_sup_left : IntermediateField.normalClosure ℚ E qbar ≤
      IntermediateField.normalClosure ℚ E qbar ⊔ D.field)
      (hE (mem_coeffIn.mp ((u.transport g).valid j).field a))

end SectionConjecture.LogBound.LocalSplitting.Receiver.Control
