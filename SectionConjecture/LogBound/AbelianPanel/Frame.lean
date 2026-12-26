import SectionConjecture.LogBound.AbelianPanel.DeRham
import SectionConjecture.LogBound.AbelianPanel.Betti

/-!
# The abelian panel in compatible cone frames

Starting from a Betti basis on the absolute variety, use the same indices
on the two sides of the comparison, with a distinguished boundary vector.
-/

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodBounds MarkedSystems GeometricFamilies
open Cell Module

namespace SectionConjecture.LogBound.AbelianPanel

variable {H : Hall} {G : AGp (Sp H.E)}
    (Y : G.pt (Sp.pt (algebraMap H.E H.A)))

/-- The relative cell over the Hall. -/
abbrev relative := pointsCell (sectionOf G 0) (sectionOf G Y)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A period panel together with the boundary and projection identities in
its two frames. Only the initial marking is prescribed. -/
structure Framed (a : Basis ι ℚ ((single G.alg).HB (base H) ℚ 1))
    (d : Basis ι H.E ((single G.alg).HN 1)) where
  m : Marking H (Unit ⊕ ι) (relative Y) 1
  c : Basis (Unit ⊕ ι) H.A ((relative Y).HN 1)
  P : Panel 2 H (Unit ⊕ ι)
  frame : m.DefinesPeriodFrame c P
  sound : P.Sound
  firstB : m.b H.zero (.inl ()) = boundaryB (sectionOf G 0) (sectionOf G Y)
    (H.seat (H.loc H.zero)) (unitB (H.seat (H.loc H.zero)) ℚ 1)
  restB (j : ι) : restrictB (sectionOf G 0) (sectionOf G Y) (H.seat (H.loc H.zero))
    (m.b H.zero (.inr j)) = constantBetti H.zero a j
  firstN : c (.inl ()) = boundary (sectionOf G 0) (sectionOf G Y)
    ((Along.singleCart (SFT.Cart.base (Sp.map (algebraMap H.E H.A)))).pullN 0 (fieldUnit H ()))
  restN (j : ι) : restrictN (sectionOf G 0) (sectionOf G Y) (c (.inr j)) =
    (Along.singleCart (G.alg.cart (Sp.map (algebraMap H.E H.A)))).pullN 1 (d j)

/-- Both absolute bases may be prescribed before forming the panel. -/
theorem framed (h : G.AbVar) (a : Basis ι ℚ ((single G.alg).HB (base H) ℚ 1))
    (d : Basis ι H.E ((single G.alg).HN 1)) : Nonempty (Framed Y a d) := by
  obtain ⟨b, hb, hb'⟩ := abelian_betti h Y H.zero a
  obtain ⟨c, hc, hc'⟩ := abelian_basis Y h d
  obtain ⟨m, P, hm, hf, hs⟩ := exists_panel 2 (compatible_eCell G h Y) 1 b c
  exact ⟨⟨m, c, P, hf, hs, by rw [hm, hb], fun j => by rw [hm, hb'], hc, hc'⟩⟩

/-- Given just the Betti basis, a compatible de Rham rank and a sound panel exist. -/
theorem exists_framed (h : G.AbVar) (a : Basis ι ℚ ((single G.alg).HB (base H) ℚ 1)) :
    ∃ d, Nonempty (Framed Y a d) := by
  obtain ⟨d⟩ := field_basis h a
  exact ⟨d, framed Y h a d⟩

end SectionConjecture.LogBound.AbelianPanel
