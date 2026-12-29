import SectionConjecture.LogBound.PlaneAnchor.TurnSweep

/-!
# Transport a turn along a map on the lifted path

The exterior and the cylinders both lift to the pullback over the interval.
A continuous map from this pullback can place the turn in a smooth family
even if that family is undefined at the central parameter. Both ends
must give the same inclusion of the reference fibre.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing.Necks.Turn

open scoped unitInterval

variable {B B' X X' Y : Type} [TopologicalSpace X] [TopologicalSpace X']
    {π : X → B} {β : I → B} {f : Y → X}
    {π' : X' → B'} {β' : I → B'} {f' : Y → X'}

/-- Lift any parametrized piece of the turn with its own time coordinate. -/
private def along {Z : Type} [TopologicalSpace Z]
    (g : C({q : X × I // π q.1 = β q.2}, X')) (M : C(I × Z, X))
    (h : ∀ t z, π (M (t, z)) = β t) : C(I × Z, X') :=
  g.comp ⟨fun q => ⟨(M q, q.1), h q.1 q.2⟩, (M.continuous.prodMk continuous_fst).subtype_mk _⟩

private theorem endpoint (g : C({q : X × I // π q.1 = β q.2}, X')) {t : I}
    (endpt : ∀ y (h : π (f y) = β t), g ⟨(f y, t), h⟩ = f' y)
    {x : X} {y : Y} (hx : π x = β t) (he : x = f y) :
    g ⟨(x, t), hx⟩ = f' y := by
  subst x
  exact endpt y hx

variable {O G : Type} [TopologicalSpace O] [TopologicalSpace Y]
    [TopologicalSpace (Option G)] {near : C(O, Y)} {neck : C(Option G × I × Circle, Y)}

/-- Place a turn over another path, keeping the actual exterior, marked
cylinders and angular twist on the reference fibre. -/
def pushAlong (D : Turn π β f near neck)
    (g : C({q : X × I // π q.1 = β q.2}, X'))
    (proj : ∀ q, π' (g q) = β' q.val.2)
    (h₀ : ∀ y (h : π (f y) = β 0), g ⟨(f y, 0), h⟩ = f' y)
    (h₁ : ∀ y (h : π (f y) = β 1), g ⟨(f y, 1), h⟩ = f' y) :
    Turn π' β' f' near neck where
  exterior := along g D.exterior D.projects
  projects t o := proj ⟨(D.exterior (t, o), t), D.projects t o⟩
  start o := endpoint g h₀ (D.projects 0 o) (D.start o)
  finish o := endpoint g h₁ (D.projects 1 o) (D.finish o)
  cylinder e :=
    { chart := along g (D.cylinder e).chart (D.cylinder e).projects
      projects t p := proj ⟨((D.cylinder e).chart (t, p), t), (D.cylinder e).projects t p⟩
      start p := endpoint g h₀ ((D.cylinder e).projects 0 p) ((D.cylinder e).start p)
      finish s z := endpoint g h₁ ((D.cylinder e).projects 1 (s, z))
        ((D.cylinder e).finish s z) }
  seam e s z hs := by
    obtain ⟨o, ho, he⟩ := D.seam e s z hs
    refine ⟨o, ho, fun t => ?_⟩
    have eq : (⟨(D.exterior (t, o), t), D.projects t o⟩ : {q : X × I // π q.1 = β q.2}) =
        ⟨((D.cylinder e).chart (t, s, z), t), (D.cylinder e).projects t (s, z)⟩ :=
      Subtype.ext (Prod.ext (he t) rfl)
    exact congrArg g eq

/-- A continuous map of total spaces only has to respect the projections
over the chosen path. -/
def push (D : Turn π β f near neck) (g : C(X, X'))
    (proj : ∀ t x, π x = β t → π' (g x) = β' t) (hf : g ∘ f = f') :
    Turn π' β' f' near neck :=
  D.pushAlong (π' := π') (β' := β') (f' := f')
    ⟨fun q => g q.val.1, g.continuous.comp continuous_subtype_val.fst⟩
    (fun q => proj q.val.2 q.val.1 q.property)
    (fun y _ => congrFun hf y) (fun y _ => congrFun hf y)

end SectionConjecture.LogBound.PlaneAnchor.Smoothing.Necks.Turn
