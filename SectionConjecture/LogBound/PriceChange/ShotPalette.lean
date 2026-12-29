import SectionConjecture.LogBound.PriceChange.IssuedRoles

/-!
# Restrict a single ordinary argument to the moving wires

The argument for the graph is fixed before the private angle. The
two active coordinates are supplied by the moving chart at each shot.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PriceChange.RoleSlots.Slots

open OAI.Analysis.Harmonic OAI.NumberTheory.Transcendence
open VolumeComparison Puiseux Arith MovingGates RowLaws PriceRows
open scoped Classical

variable {Δ : Type} [Fintype Δ] {o n : ℕ}
    (s : Slots Δ o n) (wind : Arc Δ → ℕ+) (shift : Arc Δ → Circle)
    (x : UnitAddTorus (Fin o)) (q : Orders) (D : Depths) (k a : ℝ)

/-- A single argument for all common wires, independently of the private angle. -/
theorem common_wire_free (z : UnitAddTorus (Fin n)) :
    ∀ j ∈ (wireAxes (Δ := Δ)).free,
      Puiseux.tint q.common (D.common k a) (s.phase wind shift x ∘ shared) (wire j) =
        Puiseux.tint q.common (D.common k a)
          ((Angles.ofVars (o := o) (d := n) s.common (wind ∘ shared) (shift ∘ shared)).tint
            (Fintype.equivFin _).symm (x, z)) (wire j) := by
  rintro ((_ | _) | i) hj
  · exact ((Axes.mem_free _ _ |>.mp hj).1 rfl).elim
  · exact ((Axes.mem_free _ _ |>.mp hj).2 rfl).elim
  · exact congrArg (fun c : Circle =>
      (rad q.common (D.common k a) (wire (.inr i)) : ℂ) * (c : ℂ))
      (s.phase_common wind shift x z (.inl i)).symm

/-- The same conclusion with time and errors on the arc. -/
theorem arc_wire_free (z : UnitAddTorus (Fin n)) :
    ∀ j ∈ ((wireAxes (Δ := Δ)).right (Option Δ)).free,
      Puiseux.tint q.arc (D.arc k a) (s.phase wind shift x) (arcWire j) =
        Puiseux.tint q.arc (D.arc k a)
          ((Angles.ofVars (o := o) (d := n) s.arc wind shift).tint
            (Fintype.equivFin _).symm (x, z)) (arcWire j) := by
  rintro (i | ((_ | _) | i)) hj
  · exact congrArg (fun c : Circle =>
      (rad q.arc (D.arc k a) (arcWire (.inl i)) : ℂ) * (c : ℂ))
      (s.phase_arc wind shift x z (.inl i)).symm
  · exact ((Axes.mem_free _ _ |>.mp hj).1 rfl).elim
  · exact ((Axes.mem_free _ _ |>.mp hj).2 rfl).elim
  · exact congrArg (fun c : Circle =>
      (rad q.arc (D.arc k a) (arcWire (.inr (.inr i))) : ℂ) * (c : ℂ))
      (s.phase_arc wind shift x z (.inr (.inl i))).symm

end SectionConjecture.LogBound.PriceChange.RoleSlots.Slots
