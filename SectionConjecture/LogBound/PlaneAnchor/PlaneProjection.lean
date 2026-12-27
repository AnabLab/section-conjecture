import SectionConjecture.LogBound.PlaneAnchor.MultiplierLinks
import SectionConjecture.LogBound.PlaneAnchor.PullLink
import SectionConjecture.LogBound.PlaneAnchor.PlaneMild

/-!
# Projection from the full plane face

The multiplier link uses the separately marked factors. Composing passes
puts that link on the pulled Hom, so one full-face comparison suffices.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Tangent Coefficients FlagGeneration.CurveDetection
open CurveAnchor

variable [Current] {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {ι τ : Type} [Finite ι] [Finite τ] {S : AffineChart E} {z : ι → S.A}
    {F : MvPolynomial (Option τ) S.A} {D K : Hall}
    {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
    (hz : Charted E z) (P : PlaneChart S z F)
    (Y : Panel 2 S.H n) (X : Coeff P.star.U.H n)
    {ρ : P.Y.A →+* D.A} (π : Pass D S.H)
    (M : Multiplier (Y := P.Y) (P.p (MvPolynomial.X none)) D ρ)
    (ht : (Polynomial.eval₂RingHom (algebraMap ℚ P.Y.A) (P.p (MvPolynomial.X none))).Smooth)
    (h0 : ρ (P.p (MvPolynomial.X none)) = 0)
    (factor : ∀ {H U : Hall} (e : Edge H.A U.A) (g : Pass H S.H) (a : P.Y.A →+* e.A),
      g.ψ = (e.base.comp a).comp P.x.ψ → e.base (a (P.p (MvPolynomial.X none))) = 0 →
      ∃ k : Hom H D, k.ψ.comp ρ = e.base.comp a ∧ π.toHom.comp k = g.toHom)
    (pull : ∀ {H : Hall} {L : Coeff M.star.U.H (n × Fin 2)} (k : Pass H D) (g : Pass H S.H),
      (π.comp k).ψ = g.ψ → Link (M.edge ht h0) L (Hom.id D) (Y.pull π) →
      Nonempty (Link (M.edge ht h0) L k.toHom (Y.pull g)))

variable (source : ∀ {C : Coeff P.star.U.H (n × Fin 2)}, C.Good →
    ∀ l m : Pass M.star.U.H P.star.U.H, l.ψ = m.ψ →
      Link (M.edge ht h0) (C.pull l) (Hom.id D) (Y.pull π) →
      Nonempty (Link (M.edge ht h0) (C.pull m) (Hom.id D) (Y.pull π)))

include factor pull source

/-- The full-face link, growth and richness give the projection on this plane chart. -/
theorem projection_of_multiplier (R : Coeff K (Fin 2)) (f : Pass P.star.U.H K)
    (hx : X.Good) (hr : R.Good) (wt : X.w = R.w)
    (rich : Rich (block X (R.pull f)).toArithmeticSystem)
    (growth : Mild (PlaneChart.induction S z F hz P) X (R.pull f))
    (l : Pass M.star.U.H P.star.U.H)
    (hl : l.ψ.comp P.star.loc.ψ = M.star.loc.ψ.comp M.i.ψ)
    (link : Link (M.edge ht h0) (block (X.pull l) (R.pull (f.comp l))) (Hom.id D) (Y.pull π)) :
    AtProjection Y (PlaneChart.induction S z F hz P) (block X (R.pull f)) := by
  refine atProjection Y (PlaneChart.induction S z F hz P) X (R.pull f) hx (hr.pull f)
    (wt.trans (R.pull_w f).symm) rich growth ?_
  refine links_of_multiplier hz P Y X (R.pull f) π M ht h0 factor pull ?_
  obtain ⟨u⟩ := pull_link X R f l (M.edge ht h0) (Y.pull π) ⟨link⟩
  intro m hm
  exact source (hx.tensor (hr.pull f).dual) l m (P.star.surj _ _ (hl.trans hm.symm)) u

open LegendreFamily
open scoped Topology

/-- On the Legendre line the marked strips supply the growth test. -/
theorem projection_of_strips (R : Coeff (line E).H Ix) (f : Pass P.star.U.H (line E).H)
    (hx : X.Good) (hr : R.Good) (wt : X.w = R.w)
    (rich : Rich (block X (R.pull f)).toArithmeticSystem)
    {V : Panel 2 P.star.U.H n} (xP : X.P = V.P) (overlap : MarkedStrip.ConstantChanges V)
    {L : Panel 2 (line E).H Ix} (rP : R.P = L.P) (frame : CurveAnchor.Legendre.Frame L)
    (coord_eq : ∀ a, coord (f.lift a) =
      P.star.U.H.eval a (P.star.loc.ψ (P.p (MvPolynomial.X none))))
    (strips : ∀ x : P.Y.Pt, x (P.p (MvPolynomial.X none)) = 0 →
      ∃ T : MarkedStrip V x (fun y => y (P.p (MvPolynomial.X none))), ∀ᶠ y in 𝓝 x, ∀ s u,
        P.star.loc.pt (P.star.U.H.loc s) = y → Puiseux.q u = y (P.p (MvPolynomial.X none)) →
        P.star.U.H.loc s = P.star.U.H.loc (T.mark y u))
    (l : Pass M.star.U.H P.star.U.H)
    (hl : l.ψ.comp P.star.loc.ψ = M.star.loc.ψ.comp M.i.ψ)
    (link : Link (M.edge ht h0) (block (X.pull l) (R.pull (f.comp l))) (Hom.id D) (Y.pull π)) :
    AtProjection Y (PlaneChart.induction S z F hz P) (block X (R.pull f)) :=
  projection_of_multiplier hz P Y X π M ht h0 factor pull source R f hx hr wt rich
    (mild (b := PlaneChart.induction S z F hz P) f hx hr xP overlap rP frame coord_eq strips)
    l hl link

end SectionConjecture.LogBound.PlaneAnchor
