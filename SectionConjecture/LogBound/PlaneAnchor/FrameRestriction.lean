import SectionConjecture.LogBound.PlaneAnchor.PeriodMinors

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneTest.MarkedPlane

open AlgebraicGeometry
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies Geo

variable {H K : Hall} {n : Type} [Fintype n] [DecidableEq n] [Comparison]
    (P : MarkedPlane H n) (f : Pass K H) (R : MarkedPlane K n)
    (a : SFT.Cart (Sp.map f.ψ) R.X P.X)
    (cols : ∀ j, (Cell.Along.singleCart a).pullN 1 (P.z j) = R.z j)

include cols

/-- The two Betti markings may use different bases. Only the lifted
columns on the complete curves need to agree under pullback. -/
theorem unit_cartesian (t : K.Mark) (h : IsUnit (P.matrix (f.lift t))) :
    IsUnit (R.matrix t) := by
  have e := (f.eval_lift t).symm
  -- Use the cells in the `SFT (Sp _)` form of `Cell.Along.singleCart a`, as in
  -- `Cell.Along.periodN_pullN`: the defeq `SchFT` form would unfold the cohomology groups.
  have hb := PlaneAnchor.Regular.reading_basis (X := Cell.single (C := SFT (Sp H.A)) P.X)
    (U := Cell.single (C := SFT (Sp H.A)) P.V) _ _ _ P.readings (f.lift t) h
  have hR := Readings.expresses (X := Cell.single (C := SFT (Sp K.A)) R.X)
    (U := Cell.single (C := SFT (Sp K.A)) R.V) R.readings t
  have li : LinearIndependent ℂ
      ((Cell.single (C := SFT (Sp K.A)) R.X).periodN (K.eval t) 1 ∘ R.readings.lift) := by
    have := hb.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr
      ((Cell.Along.isCart_singleCart a).bijective_pullB ℂ 1 (hol_pt_comp e)).injective)
    convert this using 1
    funext j
    simp only [Function.comp_apply]
    rw [← Cell.Along.periodN_pullN e]
    congr 1
    exact (cols j).symm
  refine Matrix.mulVec_injective_iff_isUnit.mp fun x y hxy =>
    funext (Fintype.linearIndependent_iffₛ.mp li x y ?_)
  unfold MarkedPlane.matrix at hxy
  rw [hR.mulVec x, hR.mulVec y, hxy]

/-- One frame on any Cartesian restriction to the open given by the
maximal minors of the columns. -/
theorem frame_cartesian [CohomologyFiberLaws] [GeometricPeriods.Tin] [MarkedGeneratorLaws]
    (J : Ideal H.A) (rank : ∀ s, IsUnit (P.matrix s) ↔ ¬ J ≤ RingHom.ker (H.eval s))
    (avoid : ∀ t, ¬ J ≤ RingHom.ker ((K.eval t).comp f.ψ)) :
    Lifted (Cell.singleMap R.j) R.a ∧
      ∃ Q : Panel 2 K n, Nonempty (Realizes (Cell.singleMap R.j) R.m R.a R.readings Q) := by
  refine R.frame fun t => unit_cartesian P f R a cols t ((rank _).mpr ?_)
  rw [f.eval_lift]
  exact avoid t

end SectionConjecture.LogBound.PlaneTest.MarkedPlane
