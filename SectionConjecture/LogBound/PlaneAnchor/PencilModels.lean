import SectionConjecture.LogBound.PlaneAnchor.PlaneCart
import SectionConjecture.LogBound.PlaneAnchor.SectionEdge
import OAI.NumberTheory.Transcendence.Geo.Smooth.Rdim

/-!
# One projective pencil on the section, the face and the smooth open

The strict section of the multiplier identifies its ambient equation
with the equation on each side of the collapse. The maps remember
the plane embedding, including at the labelled nodes.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneEquation

open AlgebraicGeometry CategoryTheory MvPolynomial
open OAI.AlgebraicGeometry.ZilberPink Jacobi Tangent
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {ι : Type} {d : ℕ}
    {S : AffineChart E} {z : ι → S.A} {F : MvPolynomial (Option (Terms d)) S.A}
    (P : PlaneChart S z F) (a b : Terms d → S.A)

/-- The equation over the entire time chart, before inverting time. -/
def pencil (i : Terms d) : P.Y.A :=
  P.p (C (a i) + X none * C (b i) + X none ^ 2 * X (some i))

/-- The smooth plane member is taken from the same universal family
that supplies the three loops for the span. -/
theorem star_model (A : Plain E (Terms d)) (c : Hom P.star.U.H A.H)
    (hc : ∀ i, c.ψ (A.X i) = P.star.loc.ψ (pencil P a b i))
    (sm : Smooth (universal A).π) (gc : GeometricallyConnected (universal A).π)
    (hd : ∀ x, (universal A).π.rdim x = 1) :
    let V := model (P.star.loc.ψ ∘ pencil P a b)
    ∃ u : SFT.Cart (Sp.map c.ψ) V.sft (universal A),
      V.j = u.hom ≫ (model A.X).j ∧ Smooth V.π ∧ GeometricallyConnected V.π ∧
      ∀ x, V.π.rdim x = 1 := by
  obtain ⟨u, hu⟩ := plane_cart c.ψ A.X (P.star.loc.ψ ∘ pencil P a b) hc
  have sv := MorphismProperty.of_isPullback (P := @Smooth) u.pb sm
  exact ⟨u, hu, sv, MorphismProperty.of_isPullback (P := @GeometricallyConnected) u.pb gc,
    fun x => (Scheme.Hom.rdim_baseChange u.pb x).trans (hd _)⟩

/-- Replace the canonical zero-time model by the one carrying the
normalization square. This keeps the plane coordinates of every label. -/
private theorem incidence_model {d : ℕ} {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    (a : Terms d → R) (p : R →+* S) (e : T →+* S)
    {Z : SchFT S} (z : SFT.Cart (Sp.map p) Z (model a).sft)
    (q : Terms d → T)
    (u : SFT.Cart (Sp.map e) (model (p ∘ a)).sft (model q).sft)
    (hu : (model (p ∘ a)).j = u.hom ≫ (model q).j) :
    ∃ v : SFT.Cart (Sp.map e) Z (model q).sft,
      z.hom ≫ (model a).j = v.hom ≫ (model q).j := by
  obtain ⟨b, hb⟩ := plane_cart p a (p ∘ a) (fun _ => rfl)
  let i := z.iso b
  refine ⟨((SFT.Cart.ofIso i).comp u).cast (Category.id_comp _), ?_⟩
  change _ = (i.hom.hom ≫ u.hom) ≫ _
  rw [Category.assoc, ← hu, hb, ← Category.assoc]
  rw [show i.hom.hom ≫ b.hom = z.hom from z.iso_hom b]

variable [Finite ι]

/-- Both comparisons for collapse on the actual marked section.
The zero fibre is the spread carrying the normalization maps. The
punctured model is exactly the curve from `star_model`. -/
theorem section_models (D : P.ZeroSection)
    {R : Type} [CommRing R] (p : R →+* S.A) (a₀ : Terms d → R)
    {Z : SchFT S.A} (q : SFT.Cart (Sp.map p) Z (model a₀).sft) :
    let e := P.sectionEdge D.ρ D.h0 D.s
    let Q := pencil P (p ∘ a₀) b
    let M := model Q
    let V := model (P.star.loc.ψ ∘ Q)
    ∃ (u : SFT.Cart (Sp.map e.base) Z M.sft)
      (v : SFT.Cart (Sp.map e.loc) V.sft M.sft),
      q.hom ≫ (model a₀).j = u.hom ≫ M.j ∧ V.j = v.hom ≫ M.j := by
  intro e Q M V
  have face (i : Terms d) : e.base (Q i) = p (a₀ i) := by
    have h : D.ρ (Q i) = C (p (a₀ i)) := by
      dsimp only [Q, pencil]
      rw [D.hρ]
      simp [OAI.AlgebraicGeometry.ZilberPink.Transport.splice]
      rfl
    change D.s.ψ (D.ρ (Q i)) = p (a₀ i)
    rw [h, D.zero]
    exact aeval_C _ _
  obtain ⟨t, ht⟩ := plane_cart e.base Q (p ∘ a₀) face
  obtain ⟨u, hu⟩ := incidence_model a₀ p e.base q Q t ht
  obtain ⟨v, hv⟩ := plane_cart e.loc Q (P.star.loc.ψ ∘ Q) (fun _ => rfl)
  exact ⟨u, v, hu, hv⟩

end SectionConjecture.LogBound.PlaneAnchor.PlaneEquation
