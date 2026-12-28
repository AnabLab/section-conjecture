import SectionConjecture.LogBound.PlaneAnchor.PlanePointLift
import SectionConjecture.LogBound.PlaneAnchor.FermatTwist

/-!
# The affine chart of the Fermat fibre

Prefix piece III (part of #2920). For a `PlaneSmoothing B A`, the fibre of the universal
plane curve at the Fermat form `X 2 ^ d + X 0 ^ d - X 1 ^ d` contains the affine Fermat
curve `x ^ d + y ^ d = 1` in the chart `X 1 = 1`, through `chartVec q = ![q.2, 1, q.1]`.
`exists_chart` gives this inclusion `j` as a continuous map into the fibre, with the
homogeneous coordinates that `FermatTwist.single_twist` and the rotations use.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.FermatChart

open AlgebraicGeometry
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic PeriodBounds
open MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Tangent
open PlaneEquation FermatTwist FermatGraph

variable {d : ℕ} [NeZero d]

theorem chartVec_ne_zero (q : ℂ × ℂ) : chartVec q ≠ 0 := fun h => by
  simpa [chartVec] using congrFun h 1

theorem continuous_chartVec : Continuous chartVec := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact continuous_snd
  · exact continuous_const
  · exact continuous_fst

/-- The points of the affine Fermat curve, in homogeneous coordinates. -/
def chartPoint : C(Curve d, CP (Fin 3)) where
  toFun q := CP.proj (chartVec q.val)
  continuous_toFun := continuous_iff_continuousAt.mpr fun q =>
    ((CP.regAt_proj (k := .smooth) (chartVec_ne_zero q.val)).continuousAt).comp (x := q)
      (f := fun q : Curve d => chartVec q.val)
      (continuous_chartVec.comp continuous_subtype_val).continuousAt

variable [Current] {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {ι : Type} {S : AffineChart E} {z : ι → S.A}
    {F : MvPolynomial (Option (Terms d)) S.A} {n : Type} [Fintype n] [DecidableEq n]
    {P : PlaneChart S z F} {Y : Panel 2 S.H n}

omit [NeZero d] in
/-- **The affine chart of the Fermat fibre.** -/
theorem exists_chart {B : PlaneSection P Y} {A : Plain E (Terms d)} (M : PlaneSmoothing B A) :
    ∃ j : C(Curve d, (universal A).pt (A.H.seat M.fermat)),
      ∀ q, PSpace.Rep ((model A.X).j.pt (j q).val) (chartVec q.val) := by
  obtain ⟨g, hb, hj, -⟩ := plane_point_lift (model A.X)
    (ContinuousMap.const (Curve d) (A.H.seat M.fermat)) (chartPoint (d := d)) fun q => by
      change CP.proj (chartVec q.val) ∈ (model A.X).image (A.H.seat M.fermat)
      rw [mem_fibre A M.fermat (CP.rep_proj (chartVec_ne_zero q.val)), M.equation]
      have hq : q.val.1 ^ d + q.val.2 ^ d = 1 := q.property
      simp [chartVec, hq]
  exact ⟨⟨fun q => ⟨g q, hb q⟩, (map_continuous g).subtype_mk _⟩, fun q => by
    change PSpace.Rep ((model A.X).j.pt (g q)) _
    rw [hj q]
    exact CP.rep_proj (chartVec_ne_zero q.val)⟩

end SectionConjecture.LogBound.PlaneAnchor.FermatChart
