import SectionConjecture.LogBound.PlaneAnchor.AlongSheets

/-!
# Placing a motion over the punctured locus

A comparison of the two total spaces is needed only above the chosen
path. At its ends we allow different fibres and inclusions.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing.Necks.Motion

open scoped unitInterval

variable {B B' X X' Y Y' O G : Type} [TopologicalSpace X] [TopologicalSpace X']
    [TopologicalSpace Y] [TopologicalSpace Y'] [TopologicalSpace O]
    [TopologicalSpace (Option G)] {π : X → B} {β : I → B}
    {π' : X' → B'} {β' : I → B'} {f : C(Y, X)} {g : C(Y', X)}
    {f' : C(Y, X')} {g' : C(Y', X')}
    {near : C(O, Y)} {near' : C(O, Y')}
    {neck : C(Option G × I × Circle, Y)} {neck' : C(Option G × I × Circle, Y')}
    {U : Set X} (m : C(↥U, X'))

private def onPath {A : Type} [TopologicalSpace A] (M : C(I × A, X))
    (h : ∀ t a, π (M (t, a)) = β t) (inside : ∀ t x, π x = β t → x ∈ U) :
    C(I × A, X') :=
  m.comp ⟨fun q => ⟨M q, inside q.1 _ (h q.1 q.2)⟩, M.continuous.subtype_mk _⟩

private theorem endpoint (endpt : ∀ y (h : f y ∈ U), m ⟨f y, h⟩ = f' y)
    {x : X} {y : Y} (hx : x ∈ U) (he : x = f y) : m ⟨x, hx⟩ = f' y := by
  subst x
  exact endpt y hx

/-- Transport the exterior, the closed necks and all their incidences
through a continuous map defined only on the smooth locus. -/
def pushOn (M : Motion π β f g near near' neck neck')
    (inside : ∀ t x, π x = β t → x ∈ U)
    (proj : ∀ t (q : ↥U), π q.val = β t → π' (m q) = β' t)
    (h₀ : ∀ y (h : f y ∈ U), m ⟨f y, h⟩ = f' y)
    (h₁ : ∀ y (h : g y ∈ U), m ⟨g y, h⟩ = g' y) :
    Motion π' β' f' g' near near' neck neck' where
  exterior := onPath m M.exterior M.base inside
  cylinders := onPath m M.cylinders M.projects inside
  base t o := proj t ⟨_, inside t _ (M.base t o)⟩ (M.base t o)
  projects t p := proj t ⟨_, inside t _ (M.projects t p)⟩ (M.projects t p)
  old o := endpoint m h₀ (inside 0 _ (M.base 0 o)) (M.old o)
  old' o := endpoint m h₁ (inside 1 _ (M.base 1 o)) (M.old' o)
  start p := endpoint m h₀ (inside 0 _ (M.projects 0 p)) (M.start p)
  stop p := endpoint m h₁ (inside 1 _ (M.projects 1 p)) (M.stop p)
  seam o e r z hr eq t := congrArg m (Subtype.ext (M.seam o e r z hr eq t))

end SectionConjecture.LogBound.PlaneAnchor.Smoothing.Necks.Motion
