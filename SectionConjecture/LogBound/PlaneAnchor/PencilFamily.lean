import SectionConjecture.LogBound.PlaneAnchor.AdjointOpen
import SectionConjecture.LogBound.PlaneAnchor.PencilInlet
import SectionConjecture.LogBound.PlaneAnchor.StarCurve

/-!
# The projective family on the common incidence chart

Use the given descent of the singular fibre and the prescribed
first variation. The smooth fibre on the punctured time chart is
the one used both for the affine adjoints and for the span calculation.
The ambient fibre retains its coordinates over every free coefficient.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneEquation

open AlgebraicGeometry CategoryTheory MvPolynomial
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies
open OAI.AlgebraicGeometry.ZilberPink Jacobi Tangent Coefficients.LegendreFamily
open OAI.AlgebraicGeometry.ZilberPink.Transport (splice)

variable [Current] {J : Hall} {d : ℕ} {ι N R : Type} [Finite ι] [CommRing R]
    {Z : SchFT J.A} {p : R →+* J.A} {a : Terms d → R}

/-- The section and both comparison maps, on one chart. In particular
the original plane morphism of the central fibre is unchanged. -/
structure PencilFamily (z : ι → J.A) (b : Terms d → J.A)
    (q : SFT.Cart (Sp.map p) Z (model a).sft) where
  charted : Charted J.E z
  F : MvPolynomial (Option (Terms d)) J.A
  face : IsUnit (aeval (R := J.A) (splice (X (σ := Terms d) (R := J.A)) 0) F)
  P : PlaneChart (asAffine J) z F
  D : P.ZeroSection
  g : Pass P.star.U.H (line J.E).H
  time : ∀ u, coord (g.lift u) = P.star.U.H.eval u (P.star.loc.ψ (P.p (X none)))
  infinity : IsUnit (infinityTest (pencil P (p ∘ a) b))
  central : SFT.Cart (Sp.map (P.sectionEdge D.ρ D.h0 D.s).base) Z
    (model (pencil P (p ∘ a) b)).sft
  joined : q.hom ≫ (model a).j = central.hom ≫ (model (pencil P (p ∘ a) b)).j
  generic : SFT.Cart (Sp.map (P.sectionEdge D.ρ D.h0 D.s).loc)
    (model (P.star.loc.ψ ∘ pencil P (p ∘ a) b)).sft (model (pencil P (p ∘ a) b)).sft
  plane : (model (P.star.loc.ψ ∘ pencil P (p ∘ a) b)).j =
    generic.hom ≫ (model (pencil P (p ∘ a) b)).j
  smooth : Smooth (model (P.star.loc.ψ ∘ pencil P (p ∘ a) b)).π
  connected : GeometricallyConnected (model (P.star.loc.ψ ∘ pencil P (p ∘ a) b)).π
  dimension : ∀ t, (model (P.star.loc.ψ ∘ pencil P (p ∘ a) b)).π.rdim t = 1
  compat : Compatible (Cell.single (model (P.star.loc.ψ ∘ pencil P (p ∘ a) b)).sft)
  A : Plain J.E (Terms d)
  poly : A.poly = test d J.E
  c : Hom P.star.U.H A.H
  coeff : ∀ i, c.ψ (A.X i) = P.star.loc.ψ (pencil P (p ∘ a) b i)
  smoothing : ∀ {n : Type} [Fintype n] [DecidableEq n] {Y : Panel 2 J n}
    (B : PlaneSection P Y), B.curve = (model (P.star.loc.ψ ∘ pencil P (p ∘ a) b)).sft →
      Nonempty (PlaneSmoothing B A)

/-- On the actual punctured family this is the common unit for
the affine paths and the extension of the adjoint differentials. -/
theorem PencilFamily.infinity_star {z : ι → J.A} {b : Terms d → J.A}
    {q : SFT.Cart (Sp.map p) Z (model a).sft} (L : PencilFamily z b q) :
    IsUnit (infinityTest (L.P.star.loc.ψ ∘ pencil L.P (p ∘ a) b)) := by
  rw [← map_infinityTest]
  exact L.infinity.map _

/-- Apply on the output of the simultaneous incidence and nodal restriction.
The last refinement of the coefficient chart preserves the whole face. -/
theorem pencil_family [BettiMarkingLaws] (hd : 3 ≤ d) {z : ι → J.A} {b : Terms d → J.A}
    {x : N → Fin 3 → J.A} (q : SFT.Cart (Sp.map p) Z (model a).sft)
    (onChart : PencilOn J z (p ∘ a) b x) (unit : IsUnit (infinityTest (p ∘ a))) :
    Nonempty (PencilFamily z b q) := by
  obtain ⟨hz, -, A, F, P, c, g, ht, hf, hc, hg⟩ := onChart
  obtain ⟨live, Q, v, hinf, coeff, time⟩ := adjoint_open hz P hf (p ∘ a) b unit A c g hc hg
  obtain ⟨D⟩ := Q.zero_section live
  obtain ⟨m, n, hm, hn⟩ := section_models Q b D p a q
  obtain ⟨sm, gc, dim, compat, smooth⟩ :=
    star_curve Q (p ∘ a) b A hd ht (c.comp v.toHom) coeff
  exact ⟨⟨hz, _, live, Q, D, g.comp v, time, hinf, m, hm, n, hn,
    sm, gc, dim, compat, A, ht, c.comp v.toHom, coeff, smooth⟩⟩

end SectionConjecture.LogBound.PlaneAnchor.PlaneEquation
