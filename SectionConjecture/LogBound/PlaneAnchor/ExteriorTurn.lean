import SectionConjecture.LogBound.PlaneAnchor.TurnSweep

/-!
# Restrict an exterior product to a lifted turn

Use the same reference exterior at every point of a loop in the parameter
domain. The end tracks can be checked separately for the two boundaries of
each moving cylinder.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing.Necks

open scoped unitInterval

variable {B X O Y G U : Type} [TopologicalSpace X] [TopologicalSpace O]
    [TopologicalSpace Y] [TopologicalSpace (Option G)] [TopologicalSpace U]
    {π : X → B} {β : I → B} {f : Y → X} {near : C(O, Y)}
    {neck : C(Option G × I × Circle, Y)}

/-- The start of the swept cylinder recovers the attachment in the
reference fibre. This derives the seam data without a second calculation
in that fibre. -/
def Turn.of_product (M : C(U × O, X)) (a : C(I, U)) (ha : a 1 = a 0)
    (proj : ∀ t o, π (M (a t, o)) = β t)
    (h : ∀ o, M (a 0, o) = f (near o)) (hf : Function.Injective f)
    (D : ∀ e, Moving π β f neck e)
    (lower upper : Option G → Circle → O)
    (lo : ∀ e z t, M (a t, lower e z) = (D e).chart (t, 0, z))
    (up : ∀ e z t, M (a t, upper e z) = (D e).chart (t, 1, z)) :
    Turn π β f near neck where
  exterior := ⟨fun q => M (a q.1, q.2), by fun_prop⟩
  projects := proj
  start := h
  finish o := by change M (a 1, o) = _; rw [ha, h]
  cylinder := D
  seam e s z hs := by
    rcases hs with rfl | rfl
    · exact ⟨lower e z, hf ((h _).symm.trans ((lo e z 0).trans ((D e).start _))), lo e z⟩
    · exact ⟨upper e z, hf ((h _).symm.trans ((up e z 0).trans ((D e).start _))), up e z⟩

end SectionConjecture.LogBound.PlaneAnchor.Smoothing.Necks
