import OAI.AlgebraicGeometry.ZilberPink.Jacobi.InductionCriterion
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.QuotientPullback

/-!
# Pulling a projection witness to a new chart

The open square transfers the boundary growth estimate. Together with
the square of base maps it also turns an edge over the new chart into
an edge for the original witness, with the same transverse parameter.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi FlagGeneration.CurveDetection Coefficients

variable [Tangent.Current] {S H : Hall} {m n : Type}
    [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
    {V : Panel 2 S m} {b : CurveInduction S} {b' : CurveInduction H}
    {L : Coeff b.star.U.H n}

/-- Transfer a projection witness through the base and open squares,
given full monodromy for the pulled coefficient system. -/
theorem reproject (f : Pass H S) (a : Hom b'.Y.H b.Y.H) (u : Pass b'.star.U.H b.star.U.H)
    (ht : a.ψ b.t = b'.t) (hopen : b.star.loc.comp u.toHom = a.comp b'.star.loc)
    (hbase : b.x.comp a = f.toHom.comp b'.x)
    (h : AtProjection V b L) (hr : Rich (L.pull u).toArithmeticSystem) :
    AtProjection (V.pull f) b' (L.pull u) where
  inhabited := h.inhabited
  good := h.good.pull u
  wt := h.wt
  rich := hr
  mild p hp z hz y lim rat := by
    have loc (s : b'.star.U.H.Mark) :
        b.star.loc.pt (b.star.U.H.loc (u.lift s)) =
          a.pt (b'.star.loc.pt (b'.star.U.H.loc s)) := by
      rw [u.loc_lift]
      exact congrArg (fun g => Hom.pt g (b'.star.U.H.loc s)) hopen
    have param : u.ψ (b.star.loc.ψ b.t) = b'.star.loc.ψ b'.t :=
      (DFunLike.congr_fun (congrArg Hom.ψ hopen) b.t).trans (congrArg b'.star.loc.ψ ht)
    refine h.mild (u.lift ∘ p) (u.lift.continuous.comp_continuousOn hp)
      z hz (a.pt y) ?_ ?_
    · simp only [Function.comp_apply, loc]
      exact (a.pt.continuous.tendsto y).comp lim
    · intro hy
      rw [Hom.pt_apply, ht] at hy
      simp only [Function.comp_apply, Pass.eval_lift, RingHom.comp_apply, param]
      exact rat hy
  link S' U e g k c onOpen onFace d unit one coord := by
    have interior : (u.comp g).ψ.comp b.star.loc.ψ = e.loc.comp (c.comp a.ψ) := by
      apply RingHom.ext
      intro x
      exact (congrArg g.ψ (DFunLike.congr_fun (congrArg Hom.ψ hopen) x)).trans
        (DFunLike.congr_fun onOpen (a.ψ x))
    have face : (f.comp k).ψ = (e.base.comp (c.comp a.ψ)).comp b.x.ψ := by
      apply RingHom.ext
      intro x
      exact (DFunLike.congr_fun onFace (f.ψ x)).trans
        (congrArg (e.base.comp c) (DFunLike.congr_fun (congrArg Hom.ψ hbase.symm) x))
    have he := h.link S' U e (u.comp g) (f.comp k) (c.comp a.ψ)
      interior face d unit one (by rw [RingHom.comp_apply, ht]; exact coord)
    rw [coeff_pull_comp, Panel.pull_comp] at he
    exact he

end SectionConjecture.LogBound.PlaneAnchor
