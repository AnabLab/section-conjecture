import SectionConjecture.LogBound.PlaneAnchor.PencilFamily
import SectionConjecture.LogBound.PlaneAnchor.PencilSlices

/-!
# The central and moving projective images

For C2.12–16 of trperiod, Lemma `lem:gen`, the free coefficients do
not move the original projective embedding on the central face. The
two Cartesian arrows on the star give the same projective point.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneEquation.PencilFamily

open AlgebraicGeometry CategoryTheory Set Topology
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Tangent

variable [Current] {J : Hall} {d : ℕ} {ι R : Type} [Finite ι] [CommRing R]
  {Z : SchFT J.A} {p : R →+* J.A} {a : Terms d → R}
  {z : ι → J.A} {b : Terms d → J.A}
  {q : SFT.Cart (Sp.map p) Z (model a).sft} (L : PencilFamily z b q)

local notation "M" => model (pencil L.P (p ∘ a) b)

/-- Use the same slice embedding for the original joined model and the
central point of the ambient probe, even with nonzero free coefficients. -/
theorem central_slice {B : Type} [TopologicalSpace B] [T2Space B] (e : B → J.A →+* ℂ)
    (x : J.Pt) {s : B} (he : e s = x.toRingHom) {g : Terms d → ℂ}
    {U : Set (B × (Terms d → ℂ) × ℂ)} (mem : (s, g, 0) ∈ U) :
    let X := total U (localForm e (p ∘ a) b)
    ∃ i : C(Z.pt (J.seat x), ↥X), IsEmbedding i ∧
      range i = {z | z.val.1 = (s, g, 0)} ∧
      (∀ y, (i y).val = ((s, g, 0), (model a).j.pt (q.hom.pt y.val))) ∧
      ∀ y, (i y).val = ((s, g, 0), (M).j.pt (L.central.hom.pt y.val)) := by
  intro X
  have read : ((Sp.map p).pt (J.seat x)).toRingHom ∘ a = localForm e (p ∘ a) b (s, g, 0) := by
    change ((Sp.map p).pt (Sp.pt x.toRingHom)).toRingHom ∘ a = _
    rw [localForm_face, he, Sp.map_pt, Sp.toRingHom_pt, Sp.toRingHom_pt]
    rfl
  obtain ⟨i, emb, im, rep⟩ := projective_slice a q (J.seat x) mem read
  refine ⟨i, emb, im, rep, fun y => ?_⟩
  rw [rep, ← Scheme.pt.pt_comp, L.joined, Scheme.pt.pt_comp]

/-- The embedding of a smooth point used for the probe is the one on
the chosen star. -/
theorem star_image (x : (model (L.P.star.loc.ψ ∘ pencil L.P (p ∘ a) b)).X.pt ℂ) :
    (M).j.pt (L.generic.hom.pt x) = (model (L.P.star.loc.ψ ∘ pencil L.P (p ∘ a) b)).j.pt x := by
  rw [← Scheme.pt.pt_comp, ← L.plane]

end SectionConjecture.LogBound.PlaneAnchor.PlaneEquation.PencilFamily
