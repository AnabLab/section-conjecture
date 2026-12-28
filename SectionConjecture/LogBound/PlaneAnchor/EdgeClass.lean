import OAI.AlgebraicGeometry.ZilberPink.Tangent.Paths
import OAI.NumberTheory.Transcendence.IteratedPeriods.Etale.LisseCohomology

/-!
# Transport of a chart class along a lifted tangential route

Let `E` and `E'` be pairs consisting of a boundary and a punctured open, and let `g` be a map from
the upstairs pair `E` to the downstairs pair `E'`. A route `p` between boundary points upstairs is
raised by tangential transport to the punctured opens. We prove that a total étale class on the
upstairs punctured chart has fibre values that correspond under transport, in the lisse cohomology
of the downstairs family, along the raised image of `p`.

The proof first treats an arbitrary map of schemes and an étale path between complex points
(`EdgeClass.transportHet_mapEtalePath`), and then uses the naturality of tangential transport,
`Edge.Square.send_up`.

Source: C2.16 of the plan on issue #2721, step 3 of the finite comparison.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Transport

open AlgebraicGeometry CategoryTheory
open OAI.AlgebraicGeometry.ZilberPink Tangent
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems IteratedPeriods.Etale

namespace EdgeClass

/-- The two restrictions of a total class on a cartesian pullback correspond under transport along
the image of an étale path between complex points. The images of the two endpoints may be replaced
by any points equal to them. -/
theorem transportHet_mapEtalePath {X Y : Scheme.{0}} (q : X ⟶ Y)
    {x y : X.pt ℂ} {a b : Y.pt ℂ} (e : q.pt x = a) (d : q.pt y = b)
    (p : Curves.Paths.ComplexEtalePath x y)
    {D : Cell (SFT Y)} {B : Cell (SFT X)}
    (hD : LisseCohomology D) (f : Cell.Along B D q) (hf : f.IsCart)
    (l : D.Leg (Arch.toGeomPt a)) (m : D.Leg (Arch.toGeomPt b))
    (α : Cell.Along l.cell B (Arch.toGeomPt x).hom) (hα : α.base ≫ f.base = l.arrow.base)
    (β : Cell.Along m.cell B (Arch.toGeomPt y).hom) (hβ : β.base ≫ f.base = m.arrow.base)
    (N : ℕ) [NeZero N] (n : ℤ) (z : B.Het (ZMod N) n) :
    hD.transportHet N n l m (Curves.Paths.mapEtalePath q e d p) (α.pullHet (ZMod N) n z) =
      β.pullHet (ZMod N) n z := by
  subst a b
  have h : Curves.Paths.mapEtalePath q rfl rfl p =
      (OverPoint.taut (Arch.toGeomPt x) q).pushPath (OverPoint.taut (Arch.toGeomPt y) q) p :=
    (OverPoint.Lift.pushPath_taut (f := q) p).symm
  rw [h]
  exact hD.transportHet_pushPath N n l m hf (OverPoint.taut (Arch.toGeomPt x) q)
    (OverPoint.taut (Arch.toGeomPt y) q) p α hα β hβ z

end EdgeClass

/-- The same total étale class on an upstairs punctured chart gives both
endpoint values under the actual downstairs tangential transport. -/
theorem edge_class [Tangent.Current]
    {R W R' W' : Type} [CommRing R] [CommRing W] [CommRing R'] [CommRing W']
    {E : Edge R W} {E' : Edge R' W'} (g : E.Square E')
    {x y : R →+* ℂ} {u v : W →+* ℂ} {a b : Ray E.A}
    {x' y' : R' →+* ℂ} {u' v' : W' →+* ℂ} {a' b' : Ray E'.A}
    (h : E.Runs a x u) (k : E.Runs b y v)
    (h' : E'.Runs a' x' u') (k' : E'.Runs b' y' v')
    (i : x.comp g.face = x') (j : y.comp g.face = y')
    (s : u.comp g.openMap = u') (t : v.comp g.openMap = v')
    (ha : g.Sends a a') (hb : g.Sends b b') (p : Tangent.Route x y)
    {D : Cell (SchFT W')} {B : Cell (SchFT W)}
    (hD : LisseCohomology D) (f : Cell.Along B D (Sp.map g.openMap)) (hf : f.IsCart)
    (l : D.Leg (EtalePathAction.seat u')) (m : D.Leg (EtalePathAction.seat v'))
    (α : Cell.Along l.cell B (Sp.map u)) (hα : α.base ≫ f.base = l.arrow.base)
    (β : Cell.Along m.cell B (Sp.map v)) (hβ : β.base ≫ f.base = m.arrow.base)
    (N : ℕ) [NeZero N] (z : B.Het (ZMod N) 1) :
    hD.transportHet N 1 l m (E'.up h' k' (Tangent.send g.face i j p))
      (α.pullHet (ZMod N) 1 z) = β.pullHet (ZMod N) 1 z := by
  rw [← g.send_up h k h' k' i j s t ha hb p]
  exact EdgeClass.transportHet_mapEtalePath (Sp.map g.openMap) (Tangent.seat g.openMap s)
    (Tangent.seat g.openMap t) (E.up h k p) hD f hf l m α hα β hβ N 1 z

end SectionConjecture.LogBound.PlaneAnchor.Transport
