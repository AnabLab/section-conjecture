import OAI.AlgebraicGeometry.ZilberPink.Tangent.Diagram
import OAI.NumberTheory.Transcendence.Deep.Artin.Arch

/-!
# A pointed étale edge and its original chart

For the finite comparison in C2.16, a class lives on an affine étale chart
before passage to a connected component. Record the maps back to that chart.
The upstairs face is the chosen complex point, so conjugating it requires
no new choice of component or lift.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Transport

open AlgebraicGeometry CategoryTheory
open OAI.AlgebraicGeometry.ZilberPink Tangent
open OAI.NumberTheory.Transcendence

variable {R W B : Type} [CommRing R] [CommRing W] [CommRing B] {F : Edge R W}

/-- The data retained from a pointed component of the chart `f` through `u` over `x`.
The edge already records the localization away from its parameter. -/
structure EtaleEdgeChart (F : Edge R W) (f : F.A →+* B) (x : R →+* ℂ) (u : B →+* ℂ) where
  V : Type
  [ring : CommRing V]
  edge : Edge ℂ V
  i : B →+* edge.A
  square : edge.Square F
  point : edge.base.comp i = u
  ambient : square.ambient = i.comp f
  face : square.face = x
  strict : square.e = 1
  etale : Etale (Sp.map square.ambient)

attribute [instance] EtaleEdgeChart.ring EtaleEdgeChart.etale

namespace EtaleEdgeChart

variable {f : F.A →+* B} {x y : R →+* ℂ} {u : B →+* ℂ} (C : EtaleEdgeChart F f x u)

/-- The parameter on the component is exactly the original time coordinate. -/
lemma time : C.i (f F.t) = C.edge.t := by
  rw [← RingHom.comp_apply, ← C.ambient, C.square.power, C.strict, pow_one]

include C in
/-- The square for restricting the chart class at the chosen central point. -/
lemma face_fac : Sp.map u ≫ Sp.map f = Sp.map x ≫ Sp.map F.base := by
  rw [← Sp.map_comp, ← C.point, RingHom.comp_assoc, ← C.ambient, ← C.square.onFace,
    C.face, Sp.map_comp]

/-- The punctured part of the chosen component maps to the original chart. -/
def punctured : Sp C.V ⟶ Sp B := Sp.map C.edge.loc ≫ Sp.map C.i

/-- The square for restricting a total chart class to the punctured family. -/
lemma punctured_fac :
    C.punctured ≫ Sp.map f = Sp.map C.square.openMap ≫ Sp.map F.loc := by
  rw [punctured, Category.assoc, ← Sp.map_comp, ← C.ambient, ← Sp.map_comp,
    ← C.square.onOpen, Sp.map_comp]

/-- The face point above a conjugate is the same conjugation acting on ℂ. -/
lemma conjugate (τ : ℂ →+* ℂ) (h : τ.comp x = y) : τ.comp C.square.face = y := by
  rw [C.face, h]

/-- The face route for the two lifts projects to the prescribed conjugation. -/
lemma send_via (τ : ℂ →+* ℂ) (h : τ.comp x = y) :
    Tangent.send C.square.face (x := RingHom.id ℂ) C.face (C.conjugate τ h)
      (Tangent.via τ rfl) = Tangent.via τ h :=
  Tangent.send_via _ _ _ _ _

/-- A continuous lift on the component gives a lift on the original chart.
The endpoint formulas identify the maps used for restriction to the central
and smooth fibres. Take `τ` to be the identity on the first segment. -/
lemma chart_lift {τ : ℂ →+* ℂ} {a : Ray F.A} {b : Ray C.edge.A} {v : C.V →+* ℂ}
    (hb : C.edge.Runs b τ v)
    (l : ∀ t, (Arch.toGeomPt (Sp.pt (a.point t))).Lift (Sp.map C.square.ambient))
    (hl : Continuous (fun t => (⟨(l t).hom⟩ : (Sp C.edge.A).pt ℂ)))
    (he : ∀ t, (l t).hom = Sp.map (b.point t)) :
    ∃ m : ∀ t, (Arch.toGeomPt (Sp.pt (a.point t))).Lift (Sp.map f),
      Continuous (fun t => (⟨(m t).hom⟩ : (Sp B).pt ℂ)) ∧
      (m 0).hom = Sp.map (τ.comp u) ∧ Sp.map v ≫ C.punctured = (m 1).hom := by
  let m : ∀ t, (Arch.toGeomPt (Sp.pt (a.point t))).Lift (Sp.map f) :=
    fun t => ⟨(l t).hom ≫ Sp.map C.i, by
      rw [Category.assoc, ← Sp.map_comp, ← C.ambient]
      exact (l t).fac⟩
  refine ⟨m, (Sp.map C.i).continuous_pt.comp hl, ?_, ?_⟩
  · change (l 0).hom ≫ Sp.map C.i = _
    rw [he, hb.start, ← Sp.map_comp, RingHom.comp_assoc, C.point]
  · change _ = (l 1).hom ≫ Sp.map C.i
    rw [he, hb.finish, Sp.map_comp, Category.assoc]
    rfl

end EtaleEdgeChart
end SectionConjecture.LogBound.PlaneAnchor.Transport
