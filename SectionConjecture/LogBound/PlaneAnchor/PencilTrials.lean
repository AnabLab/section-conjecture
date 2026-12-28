import SectionConjecture.LogBound.PlaneAnchor.MeasuredTrials
import SectionConjecture.LogBound.PlaneAnchor.PencilAdjoints
import SectionConjecture.LogBound.PlaneAnchor.ProjectiveReading
import SectionConjecture.LogBound.PlaneAnchor.MeasuredCoefficient

/-!
# The good coefficient on the pencil in the original marking

Apply the growth and period criteria before choosing any change of frame.
The projective chart, generators, adjoint columns and loops are those of
the marked family.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneEquation.PencilFamily

open AlgebraicGeometry MvPolynomial PlaneTest
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies Geo
open OAI.AlgebraicGeometry.ZilberPink Jacobi Tangent Coefficients

variable [Current] {J : Hall} {d : ℕ} {ι R : Type} [Finite ι] [CommRing R]
  {Z : SchFT J.A} {p : R →+* J.A} {a : Terms d → R}
  {z : ι → J.A} {b : Terms d → J.A}
  {q : SFT.Cart (Sp.map p) Z (model a).sft} (L : PencilFamily z b q)

local instance : IsNoetherianRing L.P.star.U.H.A :=
  Algebra.FiniteType.isNoetherianRing L.P.star.U.H.E L.P.star.U.H.A

variable (hd : 3 ≤ d) {n : Type} [Fintype n] [DecidableEq n]
  (m : Marking L.P.star.U.H n (Cell.single (model L.coeffsAt).sft) 1) (lat : m.Lattice)
  (u : L.Adjoints hd m)

theorem presentation : (L.measured hd m lat u).Presentation (affineEquation L.coeffsAt) := by
  have pres := patch_presentation L.coeffsAt
  refine ⟨patch_affine _ 1, pres.1, pres.2, eval_y_partial L.coeffsAt,
    congrArg Neg.neg (eval_x_partial L.coeffsAt), fun k => ⟨_, L.measured_A hd m lat u k⟩, ?_⟩
  intro t
  let φ := L.P.star.U.H.eval t
  have top : IsUnit (eval ![1, 0, 0] (form L.coeffsAt)) :=
    (IsUnit.mul_iff.mp L.infinity_star).1
  have nz := (top.map φ).ne_zero
  rw [MvPolynomial.eval₂_comp, MvPolynomial.eval₂_eq_eval_map, map_form] at nz
  have e : φ ∘ ![1, 0, 0] = ![(1 : ℂ), 0, 0] := by
    funext i
    fin_cases i <;> simp
  rw [e] at nz
  obtain ⟨j, inj, fin, eq, rep⟩ := projective_reading L.coeffsAt φ (infinity_points _ nz)
  refine ⟨j, inj, fin, ?_, rep⟩
  intro p x y h
  exact (chart_eval L.coeffsAt φ ![x, y]).trans (eq p _ h)

variable [Comparison] [GeometricPeriods.Tin]

theorem measured_trials {X : Type} [SACoord X] [TopologicalSpace X] [SASpace Set.univ X]
    (x : X → L.P.star.U.H.Mark) (cx : Continuous x) (sx : SemialgebraicMark x)
    (g : Growth X) (hx : g.marks x) :
    Nonempty (Trials g (fun t => (L.measured_unit hd m lat u (x t)).unit)) := by
  have : Smooth (L.measured hd m lat u).X.π := L.smooth
  exact (L.presentation hd m lat u).trials L.dimension (Comb.leadingTest L.coeffsAt) hd
    (Comb.regular_slice hd _ L.unit_minor L.infinity_star)
    (L.measured_unit hd m lat u) x cx sx g hx

/-- The smooth coefficient and its actual period matrix on the punctured open. -/
theorem measured_coefficient [Extraction] [CohomologyFiberLaws] [MarkedGeneratorLaws]
    [BettiMarkingLaws] :
    let M := L.measured hd m lat u
    ∃ (Q : Panel 2 L.P.star.U.H n) (D : Coeff L.P.star.U.H n),
      Nonempty (Realizes (Cell.singleMap M.j) m M.a M.readings Q) ∧
      Presents Q D ∧ D.Good ∧ m.DefinesArithmeticTransport D.toArithmeticSystem ∧
      D.grade = (fun k => if k ∈ regularSet u.e then 1 else 0) ∧ D.omega = Q.conn ∧
      ∀ s, (D.P s).val = M.matrix s := by
  have : Smooth (L.measured hd m lat u).X.π := L.smooth
  have : IsProjective (L.measured hd m lat u).X.π :=
    inferInstanceAs (IsProjective (model L.coeffsAt).π)
  exact (L.measured hd m lat u).coefficient (L.measured_unit hd m lat u)
    (regularSet u.e) (regularSet_half u.e) (L.measured_regular hd m lat u)
    (L.measured_trials hd m lat u)

end SectionConjecture.LogBound.PlaneAnchor.PlaneEquation.PencilFamily
