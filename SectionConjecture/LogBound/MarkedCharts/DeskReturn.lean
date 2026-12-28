import SectionConjecture.LogBound.MarkedCharts.DeskProjection
import OAI.AlgebraicGeometry.ZilberPink.Availability.EmbeddingReturn

/-!
# The projected embedding return in prescribed desk marks

Trmark 189–211, 372–379. The full frame on an ordinary vertex gives a return
on the marked line. Its projection must be read in the marks of the original
desk, for the same complex embedding.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.MarkedCharts.DeskProjection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink.Availability

/-- A route along an embedding, read between equal endpoints. -/
theorem via_dock {H : Hall} {x x' y' y : H.Pt} {σ τ : ℂ →+* ℂ} (hσ : σ = τ)
    (h : ∀ a, σ (x a) = y a) (h' : ∀ a, τ (x' a) = y' a) (e : x = x') (e' : y' = y) :
    H.via σ h = ((H.dock e).trans (H.via τ h')).trans (H.dock e') := by
  subst hσ e e'
  rw [Hall.dock_rfl, Hall.dock_rfl, Site.FPath.refl_trans, Site.FPath.trans_refl]

/-- A source evaluation and the common embedding identify both endpoint
locations. The desk route is the projected route with those changes of marks. -/
theorem embedding_return {J D : Hall} (C : Cage J) (g : Pass C.W D)
    {b : Hom J D} (hg : g.toHom = b.comp C.baseHom)
    (p : EmbeddingReturn C.W) (q : EmbeddingReturn D) (hφ : q.φ = p.φ)
    (hx : D.eval q.x = (C.W.eval p.x).comp (C.baseHom.ψ.comp b.ψ)) :
    let π := projection C
    let d := g.comp C.gate
    let v := d.lift (π.lift p.x)
    let w := d.lift (π.lift p.y)
    ∃ (ev : D.loc q.x = D.loc v) (ew : D.loc w = D.loc q.y),
      q.route = ((D.dock ev).trans
        (d.sendLift (π.lift p.x) (π.lift p.y) (π.sendLift p.x p.y p.route))).trans
          (D.dock ew) := by
  intro π d v w
  have hv : D.loc v = g.toHom.pt (C.W.loc p.x) := by
    rw [show v = g.lift p.x from (mark C g hg p.x).symm, g.loc_lift]
  have hw : D.loc w = g.toHom.pt (C.W.loc p.y) := by
    rw [show w = g.lift p.y from (mark C g hg p.y).symm, g.loc_lift]
  have ev : D.loc q.x = D.loc v := by
    rw [hv]
    ext a
    rw [Hom.pt_apply, hg]
    exact DFunLike.congr_fun hx a
  have ew : D.loc w = D.loc q.y := by
    rw [hw]
    ext a
    rw [Hom.pt_apply, ← p.spec, ← q.spec, hφ, ev, hv, Hom.pt_apply]
  refine ⟨ev, ew, ?_⟩
  have hr : d.sendLift (π.lift p.x) (π.lift p.y) (π.sendLift p.x p.y p.route) =
      ((p.pass π).pass d).route := by
    rw [EmbeddingReturn.pass_route, EmbeddingReturn.pass_route]
    rfl
  rw [hr]
  exact via_dock hφ _ _ ev ew

end SectionConjecture.LogBound.MarkedCharts.DeskProjection
