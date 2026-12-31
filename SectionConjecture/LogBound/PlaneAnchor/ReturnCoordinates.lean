import SectionConjecture.LogBound.PlaneAnchor.IncidencePlane
import OAI.NumberTheory.Transcendence.Geo.An.SFTPlots

/-!
# Smooth coordinates on a finite return

Use the projective map on the given normalization, then the standard
chart with middle coordinate one. Only values on the closed interval
are prescribed in the definition of the return.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence Analytic PeriodBounds MarkedSystems
open PlaneTest

private theorem finite_coordinates {p : ℝ → CP (Fin 3)} {xy : ℝ → Fin 2 → ℂ}
    (hp : SmoothOn p (Set.Icc 0 1))
    (rep : ∀ t : unitInterval, PSpace.Rep (p t) ![xy t 1, 1, xy t 0]) :
    ContDiffOn ℝ 1 (fun t => (xy t 0, xy t 1)) (Set.Icc 0 1) := by
  have chart (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : PSpace.InChart (p t) 1 :=
    (rep ⟨t, ht⟩).inChart_iff.mpr (by simp)
  have coord (j : Fin 3) :
      ContDiffOn ℝ 1 (fun t => PSpace.normVec 1 (p t) j) (Set.Icc 0 1) := by
    intro t ht
    have h := ((CP.regAt_normVec (chart t ht)).comp (hp ht)).apply j
    exact (h.contDiffAt.of_le (by simp)).contDiffWithinAt
  apply ((coord 2).prodMk (coord 0)).congr
  intro t ht
  have h := (rep ⟨t, ht⟩).mul_normVec (chart t ht)
  exact Prod.ext (by simpa using (h 2).symm) (by simpa using (h 0).symm)

/-- C2.14–16 of #2721, trperiod, Lemma `lem:gen`. The affine
coordinates of the return are continuously differentiable even at
the times where the projected curve has a node. -/
theorem return_coordinates {H J : Hall} {s₀ : H.Mark} {S : PlaneSpread H.A (H.loc s₀).toRingHom}
    {d : ℕ} {W : S.Source d} (r : W.Restriction J)
    {B : Type} [Fintype B] [DecidableEq B] [DecidableEq S.o] [DecidableEq S.a]
    (e : Rows S B ≃ FrameLabels d) (s : J.Mark) (R : r.I.Return s ((r.face e).view s)) :
    ContDiffOn ℝ 1 (fun t => (R.xy t 0, R.xy t 1)) (Set.Icc 0 1) := by
  let f : R.X.X ⟶ PSpace (Fin 3) :=
    R.c.hom ≫ r.I.c.hom ≫ r.I.π.hom ≫ r.z.hom ≫ W.m.hom.hom ≫ (PlaneEquation.model W.a).j
  refine finite_coordinates (p := fun t => f.pt (R.F t).val) ?_ ?_
  · intro t ht
    exact (f.regAt_pt _).comp (regAt_subtype.mp (R.smooth ht))
  · intro t
    simp only [f, Scheme.pt.pt_comp]
    exact R.affine t

end SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source
