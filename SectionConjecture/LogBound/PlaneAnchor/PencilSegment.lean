import SectionConjecture.LogBound.PlaneAnchor.CentralSlice
import SectionConjecture.LogBound.PlaneAnchor.RadialSweep
import SectionConjecture.LogBound.PlaneAnchor.ModelMap

/-!
# The comparison on each cut of the marked section ray

For trperiod, Lemma `lem:gen`, C2.16. Restrict the ambient lift to
the closed segment. The two evaluations are the Cartesian arrows of
the original pencil, with the prescribed projective embeddings.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneEquation.PencilFamily

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Tangent FlagGeneration.CurveDetection
open OAI.AlgebraicGeometry.ZilberPink.Transport (splice)
open SectionConjecture.LogBound.PlaneAnchor.Transport
open CurveAnchor Node.Chart.Cuts
open scoped unitInterval

variable [Current] {J : Hall} {d : ℕ} {ι R : Type} [Finite ι] [CommRing R]
  {Z : SchFT J.A} {p : R →+* J.A} {a : Terms d → R}
  {z : ι → J.A} {b : Terms d → J.A}
  {q : SFT.Cart (Sp.map p) Z (model a).sft} (L : PencilFamily z b q)

local notation "M" => model (pencil L.P (p ∘ a) b)
local notation "Y" => model (L.P.star.loc.ψ ∘ pencil L.P (p ∘ a) b)
local notation "D" => L.P.star.U.H

/-- The lift needed by `segment_sweeps`. The point of either endpoint
model is specified by its projection to the plane. -/
theorem segment_lift {B : Type} [NormedAddCommGroup B]
    (e : B → J.A →+* ℂ) {x : J.Pt} {s : B} (he : e s = x.toRingHom)
    {U : Set (B × (Terms d → ℂ) × ℂ)} {w : ℂ}
    (δ : MarkedRay D (L.P.sectionEdge L.D.ρ L.D.h0 L.D.s) x.toRingHom)
    (coord : ∀ j : I, (δ.ray.point j).comp L.P.p.toRingHom =
      MvPolynomial.eval₂Hom x.toRingHom (splice (0 : Terms d → ℂ) ((j : ℂ) * w))) :
    let X := total U (localForm e (p ∘ a) b)
    let π := fun y : X => y.val.1
    ∀ (i₀ : C(Z.pt (J.seat x), ↥X)),
      (∀ y, (i₀ y).val.2 = (M).j.pt (L.central.hom.pt y.val)) →
      ∀ (t : I) (ht : 0 < t)
        (i : C((Y).sft.pt ((D).seat ((D).loc ((cut δ t ht).lift 1))), ↥X)),
        (∀ y, (i y).val.2 = (Y).j.pt y.val) →
        ∃ k : C({v : X × I // π v.1 = rayParameter s 0 ((t : ℂ) * w) v.2}, (M).X.pt ℂ),
          (∀ v, (M).π.pt (k v) = raySegment (cut δ t ht) v.val.2) ∧
          (∀ y h, k ⟨(i y, 1), h⟩ = ((L.generic.an (raySegment_end (cut δ t ht))) y).val) ∧
          ∀ y h, k ⟨(i₀ y, 0), h⟩ = ((L.central.an (raySegment_start (cut δ t ht))) y).val := by
  intro X π i₀ central t ht i generic
  let β := rayParameter s (0 : Terms d → ℂ) ((t : ℂ) * w)
  have read (j : I) : (raySegment (cut δ t ht) j).toRingHom.comp L.P.p.toRingHom =
      MvPolynomial.eval₂Hom (e (β j).1) (splice (β j).2.1 (β j).2.2) := by
    change (Sp.pt (δ.ray.point (t * j))).toRingHom.comp _ =
      MvPolynomial.eval₂Hom (e s) (splice (0 : Terms d → ℂ) ((j : ℂ) * ((t : ℂ) * w)))
    rw [Sp.toRingHom_pt, coord, he]
    simp [mul_assoc, mul_left_comm]
  obtain ⟨k, proj, atSlice⟩ := pencil_radial (U := U) e L.P (p ∘ a) b β
    (raySegment (cut δ t ht)) read
  refine ⟨k, proj, fun y h => ?_, fun y h => ?_⟩
  · exact atSlice L.generic ⟨(i y, 1), h⟩ _ (raySegment_end (cut δ t ht)) y
      ((L.star_image y.val).trans (generic y).symm)
  · exact atSlice L.central ⟨(i₀ y, 0), h⟩ _ (raySegment_start (cut δ t ht)) y
      (central y).symm

end SectionConjecture.LogBound.PlaneAnchor.PlaneEquation.PencilFamily
