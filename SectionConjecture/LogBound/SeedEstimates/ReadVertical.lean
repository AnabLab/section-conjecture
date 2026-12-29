import SectionConjecture.LogBound.SeedEstimates.CompositeSystem
import SectionConjecture.LogBound.SeedEstimates.DriveLoops
import SectionConjecture.LogBound.LegendreBlock.Orbit

/-!
# Reading a shared vertical loop on a tensor grade

The lifted endpoint records the inverse marking change. Lift the
reverse loop so the notes at that endpoint give the prescribed
columns in the starting coordinates.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.RootedSweep

open OAI.AlgebraicGeometry.ZilberPink Tangent Transport
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds MarkedSystems Matrix
open SectionConjecture.LogBound.LegendreBlock

variable {O : VariationTuple} {I : Type} [Fintype I] [DecidableEq I]
    (V : TensorPresentation O I) {T : Type} [TopologicalSpace T] {P : MarkedLines T}
    {H : Hall} (a : Marking P H) (f : ∀ j, Pass H (O.U j))

private theorem sail_square {J : Hall} (g : Pass H J) {s : H.Pt} {u v : J.Pt}
    (e : g.pt s = u) (d : v = u) (h : g.pt s = v)
    (p : Path s s) (q : Path v v)
    (matchQ : (p.map g.pt.continuous).Homotopic (q.cast h h)) :
    (J.dock d).trans (g.send e e (H.sail (.mk p))) =
      (J.sail (.mk q)).trans (J.dock d) := by
  subst u
  subst v
  rw [g.send_sail, J.dock_rfl, Site.FPath.refl_trans, Site.FPath.trans_refl]
  exact congrArg J.sail (Path.Homotopic.Quotient.eq.mpr matchQ)

private theorem dock_via {J : Hall} {u v : J.Pt} (d : v = u) :
    via (RingHom.id ℂ) (x := v.toRingHom) (y := u.toRingHom)
      (congrArg Sol.toRingHom d) = J.dock d := by
  subst u
  rw [via_id, Hall.dock_rfl]
  rfl

theorem square_routes (s : H.Mark) (δ : O.Same O.cp (projected O f s))
    (ef : ∀ j, (f j).pt (H.loc s) = (O.U j).loc (O.cp j))
    (p : Path (H.loc s) (H.loc s)) (q : TuplePaths O O.cp O.cp)
    (hq : ∀ j, (p.map (f j).pt.continuous).Homotopic ((q j).cast (ef j) (ef j))) :
    δ.route.then (projectedRoute f s s (H.sail (.mk p))) = q.route.then δ.route := by
  funext j
  have d : (O.U j).loc (O.cp j) = (O.U j).loc ((f j).lift s) :=
    Sol.ext (RingHom.congr_fun (δ j))
  have e : δ.route j = (O.U j).dock d := dock_via d
  unfold VariationTuple.Route.then
  rw [e]
  exact sail_square (f j) ((f j).loc_lift s).symm d (ef j) p (q j) (hq j)

theorem read_vertical (x : P.Y) (p : Path (P.loc x) (P.loc x)) (hp : Marking.Vertical x p)
    (δ : O.Same O.cp (projected O f (a.mark x)))
    (ef : ∀ j, (f j).pt (H.loc (a.mark x)) = (O.U j).loc (O.cp j))
    (q : TuplePaths O O.cp O.cp)
    (hq : ∀ j, ((a.path p).map (f j).pt.continuous).Homotopic ((q j).cast (ef j) (ef j))) :
    ∃ z, P.co x = P.co z ∧ JoinedIn (P.fiber (P.base x)) x z ∧
      ∃ d : H.loc (a.mark x) = H.loc (a.mark z),
        V.shift (projects f d) * V.shift δ = V.shift δ * tupleBetti V q := by
  let X := compositeSystem V f
  obtain ⟨z, eq, path, d, hd⟩ := a.transport X x p.symm (fun t => hp _)
  refine ⟨z, eq, path, d.symm, ?_⟩
  have hb : X.betti (a.mark x) (a.mark x) (.mk (a.path p)) =
      X.shift _ _ d.symm := by
    apply inv_injective
    rw [← X.betti_symm, ← X.shift_symm]
    exact hd
  have hr := X.map_betti (a.mark x) (a.mark x) (.mk (a.path p))
  rw [hb, ← X.tr_dock] at hr
  have tr : V.tr (projectedRoute f (a.mark x) (a.mark x) (H.sail (.mk (a.path p)))) =
      V.tr (projectedRoute f (a.mark x) (a.mark z) (H.dock d.symm)) :=
    ArithmeticSystem.Integral.up_injective hr.symm
  have sq := congrArg V.tr (square_routes f (a.mark x) δ ef (a.path p) q hq)
  rw [V.tr_then, V.tr_then, tr, projected_dock, V.tr_shift, V.tr_shift, tr_tuplePaths] at sq
  apply TensorPresentation.inj_integer ℤ_[2]
  rw [map_mul, map_mul]
  exact sq

end SectionConjecture.LogBound.SeedEstimates.RootedSweep
