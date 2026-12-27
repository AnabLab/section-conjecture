import SectionConjecture.LogBound.LocalSplitting.ReceiverBounds
import SectionConjecture.LogBound.MovingGates.VertexField

/-!
# Coefficient field of the receiver substitution and walk

Trchoice 22–28 and trmark 465–483. The field for a physical leaf
can be fixed using the lifted coordinates and all markings along the
route, before choosing a complex embedding or estimating a gate.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LocalSplitting.Receiver.Lift

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux
open PeriodBounds HodgeBounds MarkedCharts MovingGates

variable {S : Bottom} (W : Coords S) {k R I Z J : Type}
  [CommRing k] [CommRing R] [Algebra (MvPolynomial I k) R] [Fintype Z] [Fintype J]
  {q : R →+* qbar} {η : I → Option Z} (l : Lift k q η) (π : S.A →+* R)
  {d : Axes J} {E : IntermediateField ℚ qbar} (u : Axes.Inputs d E Z)

local notation "s" => u.plug (l.increments W π)

/-- One finite extension works for the substituted coordinates and
every marking of the walk, including the prescribed changes of frame. -/
theorem formal_field [Algebra.Etale (MvPolynomial I k) R] [FiniteDimensional ℚ E]
    (M : MarkedChart S) {Y : Type} (r : Route S Y) :
    ∃ F : IntermediateField ℚ qbar, FiniteDimensional ℚ F ∧
      (∀ (γ : r.Markings M W) i y j, ((γ i).1 y).coeff j ∈ F) ∧
      ∀ j ∈ (s).moved, ∀ a, ((s).U j).coeff a ∈ F := by
  obtain ⟨F, hF, h⟩ := exists_field_route (M := M) (U := W) r
  obtain ⟨D⟩ := l.control W π
  obtain ⟨G, hG, h'⟩ := D.plug_field W l π u
  refine ⟨F ⊔ G, inferInstance, fun γ i y j => ?_, fun j hj a => ?_⟩
  · exact (show F ≤ F ⊔ G from le_sup_left) (h γ i y j)
  · exact (show G ≤ F ⊔ G from le_sup_right) (h' j hj a)

end SectionConjecture.LogBound.LocalSplitting.Receiver.Lift
