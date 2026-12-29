import SectionConjecture.LogBound.PlaneAnchor.DescentMatrix
import SectionConjecture.LogBound.PlaneAnchor.MarkedCollapse

/-!
# Read the geometric pinch in the original central marking

The same matrix gives the arithmetic comparison of the two marked cells
and the periods on the normalization paths. The auxiliary basis descended
from the smooth fibre enters only to certify the retained loop readings.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing.CollapseTower

open AlgebraicGeometry Module Necks.Loops
open OAI.NumberTheory.Transcendence Betti

variable {S T : Scheme.{0}} {X : SFT S} {Y : SFT T} {x : S.pt ℂ} {y : T.pt ℂ}
    {G B κ : Type} [Fintype G] [DecidableEq G] [Fintype B] [DecidableEq B]
    [Fintype κ] [DecidableEq κ]
    (f : C(Y.pt y, X.pt x)) (m : Basis κ ℚ ((Cell.single X).HB x ℚ 1))
    (b : Basis (G ⊕ B ⊕ G) ℚ ((Cell.single Y).HB y ℚ 1))

/-- Pull back the given central basis to the given smooth basis. -/
def pinchMatrix : Matrix (G ⊕ B ⊕ G) κ ℚ :=
  LinearMap.toMatrix (m.map (Cell.singleB x ℚ 1 X)) (b.map (Cell.singleB y ℚ 1 Y))
    (pullH ℚ f 1)

/-- This is the matrix required by the comparison of section rays. -/
theorem pinchMatrix_expresses :
    Expresses (pinchMatrix f m b) (pullCell f 1 ℚ ∘ m) b := by
  have h := Expresses.toMatrix (m.map (Cell.singleB x ℚ 1 X))
    (b.map (Cell.singleB y ℚ 1 Y)) (pullH ℚ f 1)
  refine (h.map (Cell.singleB y ℚ 1 Y).symm.toLinearMap).congr (fun _ => rfl) ?_
  intro i
  exact (Cell.singleB y ℚ 1 Y).symm_apply_apply (b i)

/-- The paths may have different base points. It suffices that they
read the same descended columns as the pushed adapted loops. -/
theorem pinchMatrix_read (D : Descent f (b.map (Cell.singleB y ℚ 1 Y))) (p : G → ℤ)
    {u : B ⊕ G → X.pt x} (q : ∀ t, Path (u t) (u t))
    (dual : ∀ t l, loopValue (q t) (D.c l) = if l = t then 1 else 0) :
    let A := pinchMatrix f m b
    Function.Injective A.mulVec ∧
      LinearMap.range A.mulVecLin = LinearMap.ker (logRows B p).mulVecLin ∧
      (∀ i k, A (.inl i) k = 0) ∧
      ∀ t k, A (.inr t) k = loopValue (q t) (Cell.singleB x ℚ 1 X (m k)) := by
  obtain ⟨inj, im, zero, read⟩ := D.matrix_spec (m.map (Cell.singleB x ℚ 1 X)) p
  refine ⟨inj, im, zero, fun t k => (read t k).trans ?_⟩
  symm
  conv_lhs => rw [← D.c.sum_repr (Cell.singleB x ℚ 1 X (m k))]
  simp only [map_sum, loopValue_smul, dual, Basis.map_apply]
  simp

end SectionConjecture.LogBound.PlaneAnchor.Smoothing.CollapseTower
