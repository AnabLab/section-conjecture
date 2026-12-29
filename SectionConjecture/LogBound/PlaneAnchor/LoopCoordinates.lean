import SectionConjecture.LogBound.PlaneAnchor.MarkedBasisTurn
import SectionConjecture.LogBound.PlaneAnchor.MarkedPeriods

/-!
# Measuring the same columns in a second system of loops

For trperiod, Lemma `lem:gen`, the lattice marking chosen for the cut
supplies a subdivision on the logarithmic cover. Keep the original
algebraic forms, their lifts and the order of the columns. One rational
matrix then identifies the measured periods on every sheet.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneTest.MarkedPlane

open AlgebraicGeometry CategoryTheory Matrix
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies Geo

variable {H : Hall} {n : Type} [Fintype n] [DecidableEq n] (P : MarkedPlane H n)

/-- A lattice marking together with affine representatives of its dual loops. -/
structure LoopCoordinates where
  m : Marking H n (Cell.single P.X) 1
  lattice : m.Lattice
  loops : ∀ s, GeometricLoop (Cell.singleMap P.j) m s
  cart : ∀ s, SFT.Cart (Sp.map (H.eval s)) (loops s).Y P.V
  projection : ∀ s, (loops s).v = Cell.Along.singleCart (cart s)

namespace LoopCoordinates

variable (a : P.LoopCoordinates)

/-- Replace the loops only. In particular the de Rham lifts are unchanged. -/
def plane : MarkedPlane H n :=
  { P with
    m := a.m
    lattice := a.lattice
    loops := a.loops
    cart := a.cart
    projection := a.projection }

private theorem measured_marking [Comparison] {X U : Cell (SchFT H.A)}
    {j : U ⟶ X} {m m' : Marking H n X 1} {v : n → U.HN 1}
    (p : Readings j m v) (q : Readings j m' v) (same : q.lift = p.lift)
    (s : H.Mark) {R : Matrix n n ℚ} (rows : Expresses R (m.b s) (m'.b s)) :
    q.matrix j m' v s = R.map (algebraMap ℚ ℂ) * p.matrix j m v s := by
  have h := q.expresses s
  rw [same] at h
  exact h.unique ((p.expresses s).trans (rows.mapₛₗ (X.coeffS _ 1 (algebraMap ℚ ℂ))))
    (cast_basis (m'.b s)).linearIndependent

/-- The change of coordinates precedes the choice of sheet or logarithm. -/
theorem measured [BettiMarkingLaws] [Comparison] :
    ∃ R : GL n ℚ, ∀ s,
      (a.plane P).matrix s = R.val.map (algebraMap ℚ ℂ) * P.matrix s := by
  obtain ⟨R, eq, -⟩ := marked_basis_turn P a.m
  refine ⟨R, fun s => ?_⟩
  exact measured_marking P.readings (a.plane P).readings rfl s (eq s)

end LoopCoordinates

end SectionConjecture.LogBound.PlaneTest.MarkedPlane
