import SectionConjecture.LogBound.PlaneAnchor.ChartValues
import SectionConjecture.LogBound.PlaneAnchor.ChartSection
import SectionConjecture.LogBound.PlaneAnchor.EtaleCut

/-!
# Lift rays at both ends of a route on a chart section

The two cuts can be chosen independently. The punctured route is
defined by the route on the section, before projecting to the
original smoothing.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Transport.ChartSection

open AlgebraicGeometry CategoryTheory Filter
open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open Smoothing
open scoped unitInterval Topology

private theorem push_map {V W : Scheme.{0}} (g : V ⟶ W)
    {x y : V.pt ℂ} {a b : W.pt ℂ} (e : g.pt x = a) (d : g.pt y = b)
    (p : Curves.Paths.ComplexEtalePath x y) :
    ((Arch.liftEquiv g a).symm ⟨x, e⟩).pushPath ((Arch.liftEquiv g b).symm ⟨y, d⟩) p =
      Curves.Paths.mapEtalePath g e d p := by
  subst a b
  exact OverPoint.Lift.pushPath_taut (f := g) p

variable {S J : Hall} {F : Edge S.A J.A} {B : Type} [CommRing B] {f : F.A →+* B}
    [Etale (Sp.map f)] {K : Type} [CommRing K] {x y : S.Pt} (C : ChartSection F f K)

/-- Restriction to the entire section in the face. -/
def faceSquare : ChartSquare (.of (Sp.map f)) (Sp.map F.base) :=
  ⟨Sp K, Sp.map C.square.face, Sp.map (C.edge.base.comp C.i), by
    rw [← Sp.map_comp, RingHom.comp_assoc, ← C.ambient, ← C.square.onFace, Sp.map_comp]⟩

/-- Restrict on the complement of the parameter divisor. -/
def starSquare : ChartSquare (.of (Sp.map f)) (Sp.map F.loc) :=
  ⟨Sp C.V, Sp.map C.square.openMap, Sp.map C.edge.loc ≫ Sp.map C.i, by
    rw [Category.assoc, ← Sp.map_comp, ← C.ambient, ← Sp.map_comp,
      ← C.square.onOpen, Sp.map_comp]⟩

variable (τ : K →+* ℂ) (h : τ.comp C.square.face = y.toRingHom)

/-- The face lift over a marked point. -/
def faceLift : (S.port y).Lift C.faceSquare.v :=
  (Arch.liftEquiv _ _).symm ⟨Sp.pt τ, seat C.square.face h⟩

theorem faceLift_fac :
    (C.faceLift τ h).hom ≫ C.faceSquare.w = Sp.map (τ.comp (C.edge.base.comp C.i)) :=
  (Sp.map_comp τ _).symm

/-- Lifted ray, punctured endpoint and continuous chart lift on a single segment. -/
structure Lifted (a : MarkedRay J F y.toRingHom) where
  ray : Ray C.edge.A
  endpoint : C.V →+* ℂ
  runs : C.edge.Runs ray τ endpoint
  sends : C.square.Sends ray a.ray
  overPt : endpoint.comp C.square.openMap = J.eval (a.lift 1)
  lift : ∀ t, (Arch.toGeomPt (Sp.pt (a.ray.point t))).Lift (Sp.map f)
  cont : Continuous (fun t => (⟨(lift t).hom⟩ : (Sp B).pt ℂ))
  start : (lift 0).hom = Sp.map (τ.comp (C.edge.base.comp C.i))
  finish : Sp.map endpoint ≫ C.starSquare.w = (lift 1).hom

include h in
/-- The two marks can use independent cut lengths, after choosing the chart class. -/
theorem eventually_lifted (a : MarkedRay J F y.toRingHom) :
    ∀ᶠ r in 𝓝[>] (0 : I), ∀ hr : 0 < r,
      Nonempty (C.Lifted τ (CurveAnchor.cut a r hr)) := by
  filter_upwards [etale_cut C.square C.strict h a] with r H
  intro hr
  obtain ⟨b, v, hb, hs, he, _, l, hl, heq⟩ := H hr
  have hb' : (C.atPoint τ).edge.Runs b (.id ℂ) v :=
    ⟨hb.start, hb.finish, hb.cont, hb.arg, hb.exp⟩
  obtain ⟨m, hm, i, j⟩ := (C.atPoint τ).chart_lift hb' l hl heq
  exact ⟨⟨b, v, hb, hs, he, m, hm, i, j⟩⟩

namespace Lifted

variable {C τ} {a : MarkedRay J F y.toRingHom} (L : C.Lifted τ a)

/-- The endpoint upstairs as a lift over the original punctured point. -/
def starLift : (J.port (J.loc (a.lift 1))).Lift C.starSquare.v :=
  (Arch.liftEquiv _ _).symm ⟨Sp.pt L.endpoint, seat C.square.openMap L.overPt⟩

theorem starLift_fac : L.starLift.hom ≫ C.starSquare.w = (L.lift 1).hom :=
  L.finish

/-- A route on the section lifts both comparisons in `square_of_cuts`. -/
theorem paths [Current] {b : MarkedRay J F x.toRingHom} {τ₀ : K →+* ℂ}
    (D : C.Lifted τ₀ b) (h₀ : τ₀.comp C.square.face = x.toRingHom)
    (h₁ : τ.comp C.square.face = y.toRingHom) (p : Route τ₀ τ)
    (q : Route x.toRingHom y.toRingHom) (hp : send C.square.face h₀ h₁ p = q) :
    (C.faceLift τ₀ h₀).pushPath (C.faceLift τ h₁) p = q ∧
      D.starLift.pushPath L.starLift (C.edge.up D.runs L.runs p) = b.up a q := by
  subst q
  constructor
  · exact push_map _ (seat _ h₀) (seat _ h₁) p
  · refine (push_map _ (seat _ D.overPt) (seat _ L.overPt)
      (C.edge.up D.runs L.runs p)).trans ?_
    exact C.square.send_up D.runs L.runs b.runs a.runs h₀ h₁
      D.overPt L.overPt D.sends L.sends p

end Lifted

end SectionConjecture.LogBound.PlaneAnchor.Transport.ChartSection
