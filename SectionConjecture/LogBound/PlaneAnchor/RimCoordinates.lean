import SectionConjecture.LogBound.PlaneAnchor.JoinedCuts
import SectionConjecture.LogBound.PlaneAnchor.ExteriorSubdivision

/-!
# The affine endpoints of the normalized paths

For trperiod, Lemma `lem:gen`, C2.12–16, use the positive radius at
phase one on both branches. The line endpoint includes P, where the
graph loop traverses the crossing in the reverse direction.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source.AxisDomains.JoinedCuts

open AlgebraicGeometry CategoryTheory Metric Set Smoothing PlaneEquation
open OAI.NumberTheory.Transcendence Analytic PeriodBounds MarkedSystems

variable {H J : Hall} {s₀ : H.Mark} {S : PlaneSpread H.A (H.loc s₀).toRingHom}
    {d : ℕ} {W : S.Source d} {r : W.Restriction J} {x : J.Pt}
    {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {e : B → J.A →+* ℂ} {p : B} {b : Terms d → J.A}
    {D : FamilyAxes r x e p b} {A : AxisDomains D}
    {N : Type} [DecidableEq N] {M : ComponentBasis N (branchEnds r x ∪ atInfinity r x)}

local notation "G" => ((S.o ⊕ S.a) ⊕ Unit)
local notation "pt" => J.seat x

variable {g : Terms d → ℂ}
    {f : ((S.o ⊕ S.a) ⊕ Unit) ⊕ N ⊕ ((S.o ⊕ S.a) ⊕ Unit) →
      (B × (Terms d → ℂ) × ℂ) × ℂ × ℂ → ℂ}
    (R : JoinedCuts A M g f)

local notation "view" => r.planeView x

/-- Read the labels at the prescribed radius, including its endpoint. -/
theorem rim : A.Reads g R.u := by
  apply R.moving
  simpa only [mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos R.paths.positive] using (le_refl R.u)

/-- Every crossing exits onto the curve on the upper branch. -/
theorem high (i : Option G) :
    (R.cuts.hi i).moving (p, g, 0) =
      exteriorXY (view ((r.I.c ≫ r.I.π).an pt ((A.c (A.curve (.inl i))).map R.u))) := by
  have h := R.rim.high i
  have ha : (A.c (A.curve (.inl i))).map R.u ∉ atInfinity r x := by
    simpa only [Path.target] using R.paths.curve.avoids (A.curve (.inl i)) 1
  have ht := exteriorXY_of_rep (z := ((D.chart i).chart g).xy ((p, g, 0), 0, R.u))
    (x := _) (by exact Classical.byContradiction ha) h
  rw [R.cuts.upper, ht]
  simp [Node.Chart.upper]

/-- At a self-intersection the lower branch is on the same curve. -/
theorem low_self (i : {i // pencilSigns S i ≠ 1}) :
    (R.cuts.lo (some i.val)).moving (p, g, 0) =
      exteriorXY (view ((r.I.c ≫ r.I.π).an pt ((A.c (A.curve (.inr i))).map R.u))) := by
  have h := R.rim.self i
  have ha : (A.c (A.curve (.inr i))).map R.u ∉ atInfinity r x := by
    simpa only [Path.target] using R.paths.curve.avoids (A.curve (.inr i)) 1
  rw [R.cuts.lower, exteriorXY_of_rep (by exact Classical.byContradiction ha) h]
  simp [Node.Chart.lower]

/-- On the joining line the tree and every attachment use the lower branch. -/
theorem low_line (i : Option {i // pencilSigns S i = 1}) :
    (R.cuts.lo (i.map Subtype.val)).moving (p, g, 0) =
      exteriorXY (view ((r.I.l ≫ r.I.π).an pt ((A.k (A.line i)).map R.u))) := by
  have h := R.rim.line i
  have ha : (A.k (A.line i)).map R.u ∉ lineInfinity r x := by
    simpa only [Path.target] using R.paths.line.avoids (A.line i) 1
  rw [R.cuts.lower, exteriorXY_of_rep (by exact Classical.byContradiction ha) h]
  simp [Node.Chart.lower]

end SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source.AxisDomains.JoinedCuts
