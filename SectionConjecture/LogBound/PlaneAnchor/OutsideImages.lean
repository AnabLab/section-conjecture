import SectionConjecture.LogBound.PlaneAnchor.IncidencePlane

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative.IncidenceSpread

open AlgebraicGeometry CategoryTheory Set
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems

/-- Removing all the normalized nodes ensures no further identifications
between the two exteriors or with either deleted disk family. -/
theorem outside_images {H : Hall} (I : IncidenceSpread H) (s : (Sp H.A).pt ℂ)
    {U : Set (I.C.pt s)} {V : Set (I.J.pt s)}
    (cu : (I.c ≫ I.π).an s ⁻¹' range (I.i.an s) ⊆ U)
    (lv : (I.l ≫ I.π).an s ⁻¹' range (I.i.an s) ⊆ V) :
    let f := (I.c ≫ I.π).an s
    let g := (I.l ≫ I.π).an s
    f ⁻¹' (f '' U ∪ g '' V) = U ∧ g ⁻¹' (f '' U ∪ g '' V) = V := by
  intro f g
  have cf (x : I.C.pt s) : I.π.an s (I.c.an s x) = f x := by
    simp only [f, SFT.comp_an, ContinuousMap.comp_apply]
  have lg (x : I.J.pt s) : I.π.an s (I.l.an s x) = g x := by
    simp only [g, SFT.comp_an, ContinuousMap.comp_apply]
  constructor
  · ext x
    change f x ∈ f '' U ∪ g '' V ↔ x ∈ U
    refine ⟨?_, fun hx => Or.inl ⟨x, hx, rfl⟩⟩
    intro hx
    by_cases h : f x ∈ range (I.i.an s)
    · exact cu h
    have unique := I.offNodes s (f x) h
    rcases hx with ⟨y, hy, eq⟩ | ⟨y, _, eq⟩
    · have e := I.curve_injective s (unique.unique ((cf y).trans eq) (cf x))
      exact e ▸ hy
    · exact (I.curve_ne_line x y (unique.unique (cf x) ((lg y).trans eq))).elim
  · ext x
    change g x ∈ f '' U ∪ g '' V ↔ x ∈ V
    refine ⟨?_, fun hx => Or.inr ⟨x, hx, rfl⟩⟩
    rintro (⟨y, _, eq⟩ | ⟨y, hy, eq⟩)
    · by_cases h : g x ∈ range (I.i.an s)
      · exact lv h
      exact (I.curve_ne_line y x ((I.offNodes s (g x) h).unique
        ((cf y).trans eq) (lg x))).elim
    · have e := I.line_injective s eq
      exact e ▸ hy

end SectionConjecture.LogBound.PlaneAnchor.Relative.IncidenceSpread
