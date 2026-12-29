import SectionConjecture.LogBound.CurveAnchor.AnchorMaps
import SectionConjecture.LogBound.CurveAnchor.ChartPair
import SectionConjecture.LogBound.CurveAnchor.Link

/-!
# The two coordinates on every edge of the projection test

Use the two commuting squares on rings supplied by the test. The
first identifies the Legendre coordinates in the punctured open
and the second identifies the ratio on the boundary.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.LegendreTest

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Tangent Coefficients LegendreFamily
open FlagGeneration.CurveDetection LegendreBlock CurveAnchor.Legendre KummerPanel

variable {H D U : Hall} {b : CurveInduction H} {e : Edge D.A U.A}
    {f : Pass U b.star.U.H} {g : Pass D H} {a : b.Y.A →+* e.A}

private lemma on_open (hf : f.ψ.comp b.star.loc.ψ = e.loc.comp a)
    (x : b.Y.A) : f.ψ (b.star.loc.ψ x) = e.loc (a x) :=
  DFunLike.congr_fun hf x

private lemma on_face (hg : g.ψ = (e.base.comp a).comp b.x.ψ)
    (x : H.A) : e.base (a (b.x.ψ x)) = g.ψ x :=
  DFunLike.congr_fun hg.symm x

private lemma open_constants (hf : f.ψ.comp b.star.loc.ψ = e.loc.comp a)
    (l : Pass b.star.U.H (line H.E).H) (r : H.E) :
    e.loc (a (algebraMap H.E b.Y.A r)) =
      (l.comp f).ψ (algebraMap H.E (line H.E).A r) := by
  rw [← on_open hf]
  change f.ψ (b.star.loc.ψ (algebraMap H.E b.Y.A r)) =
    f.ψ (l.ψ (algebraMap H.E (line H.E).A r))
  rw [b.star.loc.comm r, l.comm r]

private lemma face_constants (hg : g.ψ = (e.base.comp a).comp b.x.ψ)
    (x : D.Pt) (r : H.E) :
    x (e.base (a (algebraMap H.E b.Y.A r))) = algebraMap H.E ℂ r := by
  have h := on_face hg (algebraMap H.E H.A r)
  rw [b.x.comm, g.comm] at h
  exact (congrArg x h).trans (x.commutes _)

variable {y : H.Aˣ} {c : H.E} {f₁ f₂ : Pass b.star.U.H (line H.E).H}

/-- Obtain the two unit coordinates for the supplied passes and
edge, preserving the multiplier ratio through the base change. -/
theorem edge_coordinates (hc : c ≠ 0) (maps : Maps y c b f₁ f₂)
    (hf : f.ψ.comp b.star.loc.ψ = e.loc.comp a) (hg : g.ψ = (e.base.comp a).comp b.x.ψ)
    (δ : e.A) (hδ : IsUnit δ) (hδ0 : e.base δ = 1) (ht : e.t = a b.t * δ) :
    ∃ (C : Coordinate e (f₁.comp f)) (C' : Coordinate e (f₂.comp f)),
      e.base C'.u = e.base C.u * g.ψ y := by
  let k := algebraMap H.E b.Y.A c
  let u := b.x.ψ y
  have hk : IsUnit k := (isUnit_iff_ne_zero.mpr hc).map _
  have hu : IsUnit u := y.isUnit.map _
  obtain ⟨hd,h₁,h₂,hx,hz⟩ := maps
  rw [← on_face hg y]
  apply coordinate_pair (a.comp (algebraMap H.E b.Y.A)) (face_constants hg)
    (open_constants hf f₁) (open_constants hf f₂) (a b.t) (a k) (a u) δ
    (hk.map a) (hu.map a) hδ hδ0 ht
  · simpa only [map_add,map_mul,map_sub,map_one] using hd.map a
  · simpa only [map_pow,map_mul,map_sub,map_one] using h₁.map a
  · simpa only [map_pow,map_add,map_mul,map_sub,map_one] using h₂.map a
  · change f.ψ (f₁.ψ _) = _
    rw [hx, on_open hf, map_mul]
  · have h := congrArg f.ψ hz
    rw [map_mul, on_open hf, on_open hf] at h
    simpa only [map_add,map_mul,map_sub,map_one] using! h

variable {S : Hall} {v : S.Aˣ} {z : C(S.Mark, ℂ)}

/-- The entire link field of the projection test. -/
theorem edge_link [Current] (hz : ∀ s, Complex.exp (z s) = S.eval s v)
    (p : Pass H S) (m : Model H.E) (hc : c ≠ 0)
    (maps : Maps (Units.map p.ψ.toMonoidHom v) c b f₁ f₂)
    (hf : f.ψ.comp b.star.loc.ψ = e.loc.comp a) (hg : g.ψ = (e.base.comp a).comp b.x.ψ)
    (δ : e.A) (hδ : IsUnit δ) (hδ0 : e.base δ = 1) (ht : e.t = a b.t * δ) :
    Nonempty (Link e ((hom m.L f₁ f₂).pull f) (Hom.id D)
      (((kummerPanel hz).pull p).pull g)) := by
  obtain ⟨C,C',hu⟩ := edge_coordinates hc maps hf hg δ hδ hδ0 ht
  exact link hz m f₁ f₂ f p g C C' hu

end SectionConjecture.LogBound.LegendreTest
