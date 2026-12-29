import OAI.AlgebraicGeometry.ZilberPink.Tangent.BaseChange
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PathAction
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.MarkedSpreads

/-!
# Étale routes through a specified point of a division cover

A complex source point determines an upstairs route with a complex
endpoint. The endpoint need not have the chosen embedding of an
enlarged field of constants. No such restriction is needed for the
affine statement or the identification with finite étale transport.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink

namespace SectionConjecture.LogBound.AbelianPanel

section Affine

variable {A B : Type} [CommRing A] [CommRing B] [IsNoetherianRing A]
    {x y : A →+* ℂ}

/-- Prescribe any source division point on an affine finite étale cover.
The endpoint is a complex point over y. The route between these specified
endpoints is unique, even when the cover is disconnected. -/
theorem lift_affine_route (f : A →+* B) (he : f.Etale) (hf : f.Finite)
    (a : B →+* ℂ) (e : a.comp f = x) (r : Tangent.Route x y) :
    ∃ b : B →+* ℂ, ∃ j : b.comp f = y, ∃! q : Tangent.Route a b,
      Tangent.send f e j q = r := by
  let : Algebra A B := f.toAlgebra
  have : Algebra.Etale A B := he
  have : Module.Finite A B := hf
  obtain ⟨b, j, q, hq⟩ := Tangent.lift_send (R := A) (B := B) (a := a) e r
  refine ⟨b, j, q, hq, ?_⟩
  intro q' hq'
  exact Tangent.injective_send (R := A) (B := B) (a := a) (b := b) e j
    (hq'.trans hq.symm)

variable [Algebra A B] [Algebra.Etale A B] [Module.Finite A B]
    [ConnectedSpace (PrimeSpectrum A)]

open OAI.NumberTheory.Transcendence.Curves.Paths

omit [IsNoetherianRing A] in
private lemma affine_route_target_aux {u v : (Sp B).pt ℂ} {c d : (Sp A).pt ℂ}
    (e : (Sp.map (algebraMap A B)).pt u = c)
    (j : (Sp.map (algebraMap A B)).pt v = d)
    (q : ComplexEtalePath u v) (a : Sol (Arch.toGeomPt c).rv B)
    (ha : a.toRingHom = (Arch.toGeomPt u).rv) :
    ((mapEtalePath _ e j q).trSol a).toRingHom = (Arch.toGeomPt v).rv := by
  subst c d
  let b : Sol (algebraMap A B) B := ⟨RingHom.id B, fun _ => rfl⟩
  have hb : a = EtSite.ev (Arch.toGeomPt u) b := by
    apply Sol.ext
    intro z
    exact DFunLike.congr_fun ha z
  rw [hb]
  change (((EtSite.spMap (algebraMap A B)).sendPath q).trSol
    (EtSite.ev (Arch.toGeomPt u) b)).toRingHom = _
  rw [Site.FPath.trSol_ev]
  rfl

omit [IsNoetherianRing A] in
/-- The endpoint of any lift is the image of the given solution under
the finite étale fibre functor. Only the base needs to be connected. -/
lemma affine_route_target (a : Sol x B) (b : B →+* ℂ)
    (e : a.toRingHom.comp (algebraMap A B) = x) (j : b.comp (algebraMap A B) = y)
    (q : Tangent.Route a.toRingHom b) :
    (EtalePathAction.sol (Tangent.send (algebraMap A B) e j q) a).toRingHom = b := by
  exact (affine_route_target_aux (A := A) (B := B)
    (Tangent.seat _ e) (Tangent.seat _ j) q ((EtalePathAction.read x).symm a)
    (Sp.toRingHom_pt a.toRingHom).symm).trans (Sp.toRingHom_pt b)

/-- Use the actual transported endpoint as the target of the upstairs
cohomology tower, without choosing any marked presentation of that cover. -/
theorem lift_affine_route_sol (a : Sol x B) (r : Tangent.Route x y) :
    let b := EtalePathAction.sol r a
    ∃! q : Tangent.Route a.toRingHom b.toRingHom,
      Tangent.send (algebraMap A B)
        (show a.toRingHom.comp (algebraMap A B) = x from RingHom.ext a.commutes')
        (show b.toRingHom.comp (algebraMap A B) = y from RingHom.ext b.commutes') q = r := by
  have e : a.toRingHom.comp (algebraMap A B) = x := RingHom.ext a.commutes'
  obtain ⟨b, j, q, hq, hu⟩ := lift_affine_route (algebraMap A B)
    (RingHom.etale_algebraMap.mpr inferInstance) (RingHom.finite_algebraMap.mpr inferInstance)
    a.toRingHom e r
  have eb := affine_route_target a b e j q
  rw [hq] at eb
  subst b
  exact ⟨q, hq, hu⟩

end Affine

section Marked

variable {H J : Hall} (φ : Pass J H) (s : J.Mark) (x y : H.Mark)
    (e : φ.pt (J.loc s) = H.loc x) (r : H.Route (H.loc x) (H.loc y))

/-- The only additional point condition for marking an arbitrary lifted
endpoint is agreement with the distinguished embedding of the constants. -/
theorem mark_lifted_route (b : J.A →+* ℂ) (j : b.comp φ.ψ = (H.loc y).toRingHom)
    (q : Tangent.Route (J.loc s).toRingHom b)
    (hq : Tangent.send φ.ψ (show (J.loc s).toRingHom.comp φ.ψ = (H.loc x).toRingHom from
      congrArg (fun u : H.Pt => u.toRingHom) e) j q = r)
    (hc : ∀ d : J.E, b (algebraMap J.E J.A d) = algebraMap J.E ℂ d) :
    ∃ t : J.Mark, ∃ f : φ.pt (J.loc t) = H.loc y,
      ∃ q : J.Route (J.loc s) (J.loc t), φ.send e f q = r := by
  obtain ⟨t, ht⟩ := J.surjective (⟨b, hc⟩ : J.Pt)
  have ht' : (J.loc t).toRingHom = b := congrArg (fun u : J.Pt => u.toRingHom) ht
  subst b
  have f : φ.pt (J.loc t) = H.loc y := by
    apply Sol.ext
    intro d
    exact DFunLike.congr_fun j d
  exact ⟨t, f, q, hq⟩

/-- For a finite étale pass with unchanged constants every route lifts
from every specified marked point. No condition on the anchors is needed. -/
theorem lift_marked_route (he : φ.ψ.Etale) (hf : φ.ψ.Finite) (hc : J.E ≤ H.E) :
    ∃ t : J.Mark, ∃ f : φ.pt (J.loc t) = H.loc y,
      ∃ q : J.Route (J.loc s) (J.loc t), φ.send e f q = r := by
  have : IsNoetherianRing H.A := Algebra.FiniteType.isNoetherianRing H.E H.A
  have es : (J.loc s).toRingHom.comp φ.ψ = (H.loc x).toRingHom :=
    congrArg (fun u : H.Pt => u.toRingHom) e
  obtain ⟨b, j, q, hq, -⟩ := lift_affine_route φ.ψ he hf (J.loc s).toRingHom
    es r
  refine mark_lifted_route φ s x y e r b j q hq ?_
  intro d
  let c := IntermediateField.inclusion hc d
  have hcd : IntermediateField.inclusion φ.le c = d := Subtype.ext rfl
  rw [← hcd, ← φ.comm]
  exact (DFunLike.congr_fun j (algebraMap H.E H.A c)).trans ((H.loc y).commutes c)

end Marked

end SectionConjecture.LogBound.AbelianPanel
