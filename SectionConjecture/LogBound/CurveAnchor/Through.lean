import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Routes.AffineModel
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.Degeneration

/-!
# Arithmetic transport through a section of the face

Project two routes to the arithmetic base. When their projections
agree, one differs from the other by analytic legs up to closure.
This reduces the boundary-link identity for an arbitrary route to
the identity on the section and comparison on analytic paths.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.CurveAnchor
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems Curves
open OAI.AlgebraicGeometry.ZilberPink.Jacobi.Route

/-- Both images have the same projection to the arithmetic base.
Use density of paths only on the difference with trivial projection. -/
theorem all_routes {B D : Hall} (g j : Hom B D) {x y : B.Pt} {u v o z : D.Pt}
    (gx : g.pt x = u) (gy : g.pt y = v) (jx : j.pt x = o) (jy : j.pt y = z)
    (r : B.Route x y) (P : D.Route u v → Prop) (hc : IsClosed {s | P s})
    (h : ∀ (a : πpath u o) (b : πpath z v),
      P ((D.sail a).trans ((j.send jx jy r).trans (D.sail b)))) :
    P (g.send gx gy r) := by
  let b : πpath z v := .mk (PathConnectedSpace.somePath z v)
  let q := (j.send jx jy r).trans (D.sail b)
  have e : color (base D) ((g.send gx gy r).trans q.symm) = 1 := by
    unfold q Hom.send Hall.sail
    rw [color_trans, color_symm, color_trans, color_arch,
        color_send (base B), color_send (base B), one_mul, inv_mul_cancel]
  obtain ⟨p, hp⟩ := (mem_range_sail D _).mpr e
  suffices hs : P ((sail D p).trans q) by
    rwa [hp, Site.FPath.trans_assoc, Site.FPath.symm_trans, Site.FPath.trans_refl] at hs
  refine ProPath.denseRange_of.induction_on p
    (hc.preimage (Site.FPath.continuous_trans.comp
      ((continuous_sail D).prodMk (continuous_const (y := q))))) (fun a => ?_)
  rw [sail_of]
  exact h a b

open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection

variable [Current] {B D U : Hall} {m n : Type}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {e : Edge D.A U.A} (L : ArithmeticSystem 2 U n) (V : ArithmeticSystem 2 D m)
    {s t o z : D.Mark}

/-- The dyadic matrix equation in the arithmetic field of a boundary
link. The target can itself be pulled back along a face projection. -/
def Agrees (a : MarkedRay U e (D.eval s)) (b : MarkedRay U e (D.eval t))
    (A B' : Matrix m n ℚ) (r : D.Route (D.loc s) (D.loc t)) : Prop :=
  (V.tr s t r).val * A.map (algebraMap ℚ ℚ_[2]) =
    B'.map (algebraMap ℚ ℚ_[2]) * (L.tr (a.lift 1) (b.lift 1) (a.up b r)).val

/-- Reduce the arithmetic comparison along the face map to comparison
along a second map and two analytic legs. The middle two endpoints,
including their markings, may differ. -/
theorem through (g j : Hom B D) {x y : B.Pt}
    (gx : g.pt x = D.loc s) (gy : g.pt y = D.loc t)
    (jx : j.pt x = D.loc o) (jy : j.pt y = D.loc z)
    (a : MarkedRay U e (D.eval s)) (b : MarkedRay U e (D.eval t))
    (w : MarkedRay U e (D.eval o)) (u : MarkedRay U e (D.eval z))
    (A F Q R : Matrix m n ℚ) (r : B.Route x y)
    (left : ∀ p, Agrees L V a w A Q (D.sail p))
    (mid : Agrees L V w u Q R (j.send jx jy r))
    (right : ∀ p, Agrees L V u b R F (D.sail p)) :
    Agrees L V a b A F (g.send gx gy r) := by
  apply all_routes g j gx gy jx jy r
  · exact isClosed_eq
      ((Units.continuous_val.comp (V.continuous_tr s t)).matrix_mul continuous_const)
      (continuous_const.matrix_mul (Units.continuous_val.comp
        ((L.continuous_tr _ _).comp (e.continuous_up a.runs b.runs))))
  intro p q
  have l := left p
  have h := right q
  unfold Agrees MarkedRay.up at l h mid ⊢
  erw [V.tr_trans _ o _, V.tr_trans o z _, e.up_trans a.runs w.runs b.runs,
      e.up_trans w.runs u.runs b.runs, L.tr_trans _ (w.lift 1) _, L.tr_trans _ (u.lift 1) _,
      Units.val_mul, Units.val_mul, Units.val_mul, Units.val_mul]
  simp only [Matrix.mul_assoc]
  rw [l, ← Matrix.mul_assoc _ (Q.map _) _, mid, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h]
  simp only [Matrix.mul_assoc]
  rfl

end SectionConjecture.LogBound.CurveAnchor
