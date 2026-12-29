import SectionConjecture.LogBound.PlaneAnchor.CentralPaths
import OAI.NumberTheory.Transcendence.Geo.Point.Section

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Relative.IncidenceSpread

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Analytic

/-- C2.16 of #2721 for trperiod, Lemma `lem:gen`. Realize a smooth
affine path on the normalization as an ordered central return. The
pointwise parametrization, including any pauses, is retained. -/
theorem normalized_return {H : Hall} (I : IncidenceSpread H) (s : H.Mark)
    (view : I.Z.pt (H.seat (H.loc s)) → (PSpace (Fin 3)).pt ℂ)
    {X : SchFT ℂ} [Smooth X.π] (c : SFT.Cart (Sp.map (H.eval s)) X I.C)
    (hs : (Sp.map (H.eval s)).pt (Sp.pt (RingHom.id ℂ)) = H.seat (H.loc s))
    (F : ℝ → X.ratPt) (smooth : SmoothOn F (Set.Icc 0 1))
    (aff : ∀ t : unitInterval, PSpace.InChart
      (view ((I.c ≫ I.π).an (H.seat (H.loc s)) (c.ptEquiv' hs (F t)))) 1) :
    ∃ r : I.Return s view, ∀ t : unitInterval, r.atCurve t = c.ptEquiv' hs (F t) := by
  let x : Option Unit → (SFT.base (Sp ℂ) ⟶ X) :=
    fun i => X.sectionEquiv (i.elim (F 1) fun _ => F 0)
  have e (i : Option Unit) :
      (SFT.markMap x).an (Sp.pt (RingHom.id ℂ))
        (SFT.markPt (Sp.pt (RingHom.id ℂ)) (Option Unit) i) = i.elim (F 1) fun _ => F 0 := by
    rw [SFT.Hom.an_apply, SFT.markMap_pt, SFT.pt_sectionEquiv]
  let q : Path (F 0) (F 1) :=
    { toFun := fun t => F t
      continuous_toFun :=
        smooth.continuousOn.comp_continuous continuous_subtype_val fun t => t.2
      source' := rfl
      target' := rfl }
  let v (t : ℝ) := view ((I.c ≫ I.π).an (H.seat (H.loc s)) (c.ptEquiv' hs (F t)))
  refine ⟨{ X := X, c := c, seat_eq := hs, x := x, p := q.symm.cast (e none) (e (some ()))
            F := F, smooth := smooth, path := fun t => ?_
            xy := fun t => ![PSpace.normVec 1 (v t) 2, PSpace.normVec 1 (v t) 0]
            affine := fun t => ?_ }, fun t => rfl⟩
  · change F t = F (unitInterval.symm (unitInterval.symm t))
    rw [unitInterval.symm_symm]
  · convert (aff t).rep using 1
    funext j
    fin_cases j
    · rfl
    · exact (aff t).normVec_self.symm
    · rfl

end SectionConjecture.LogBound.PlaneAnchor.Relative.IncidenceSpread
