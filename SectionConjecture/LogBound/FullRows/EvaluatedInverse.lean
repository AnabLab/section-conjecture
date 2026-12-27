import SectionConjecture.LogBound.FullRows.EvaluatedPerm

/-!
# The inverse of an evaluated gate

Lemma 22.1 (`lem:compile5`, trmean.tex 55–58: the leaf gates on full arrays "have bounded scaled
log norms, as do their inverses") and W5 of the addendum (line 1202: "Every gate and inverse").
If at some window the matrix of a gate is the evaluation of a unit of series at a port, relabelled
along a port equivalence, and the unit and its inverse converge absolutely at that port, then the
inverse matrix of the gate there is the evaluation of the inverse unit. So for a stored unit the
inverse is not a separate datum: it follows from convergence and the unit law.

* `FullRows.evalM_inv_mul_submatrix`: the relabelled evaluations of `G.inv` and `G.val` multiply to
  the identity.
* `FullRows.eq_evalM_inv_of_mul_eq_one`: a right inverse of such a matrix is the relabelled
  evaluation of `G.inv`; `FullRows.back_eq_evalM_inv` for the matrix `back` of a gate.
-/

namespace SectionConjecture.LogBound.FullRows

noncomputable section

open Matrix
open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux
open Schanuel Schanuel.Presentation Schanuel.Circuit

variable {J K : Type} [Field K] [Fintype J] {f : ValuationType} [CompleteSpace f.Top]
  {X' P' : Type} [Fintype X'] [DecidableEq X'] [Fintype P'] [DecidableEq P']

/-- The relabelled evaluations of a unit and of its inverse are inverse matrices, when both
converge absolutely at the port. -/
theorem evalM_inv_mul_submatrix (p : Port J K f) (rel : X' ≃ P')
    (G : (Matrix P' P' (Puiseux J K))ˣ) (h : p.Absolute G.val) (h' : p.Absolute G.inv) :
    (p.evalM G.inv).submatrix rel rel * (p.evalM G.val).submatrix rel rel = 1 := by
  rw [submatrix_mul_equiv, ← Port.evalM_mul h' h, G.inv_val, Port.evalM_one,
    submatrix_one_equiv]

/-- **A right inverse of an evaluated matrix is the evaluation of the inverse unit.** If `M` is
the evaluation of `G.val` at the port `p`, relabelled along `rel`, `G.val` and `G.inv` converge
absolutely there and `M * N = 1`, then `N` is the evaluation of `G.inv`, relabelled along `rel`. -/
theorem eq_evalM_inv_of_mul_eq_one (p : Port J K f) (rel : X' ≃ P')
    (G : (Matrix P' P' (Puiseux J K))ˣ) (h : p.Absolute G.val) (h' : p.Absolute G.inv)
    {M N : Matrix X' X' ℂ} (hM : M = (p.evalM G.val).submatrix rel rel) (hMN : M * N = 1) :
    N = (p.evalM G.inv).submatrix rel rel := by
  have e := evalM_inv_mul_submatrix p rel G h h'
  rw [← hM] at e
  calc N = ((p.evalM G.inv).submatrix rel rel * M) * N := by rw [e, Matrix.one_mul]
    _ = (p.evalM G.inv).submatrix rel rel * (M * N) := Matrix.mul_assoc _ _ _
    _ = (p.evalM G.inv).submatrix rel rel := by rw [hMN, Matrix.mul_one]

omit [Fintype X'] [DecidableEq X'] in
/-- **The inverse of an evaluated gate is evaluated from the inverse unit** (W5: "Every gate and
inverse"). If at the window `k` the matrix of `V` is the evaluation of `G.val` at the port `p`,
relabelled along `rel`, and `G.val` and `G.inv` converge absolutely there, then the inverse matrix
of `V` at `k` is the evaluation of `G.inv`, relabelled along `rel`. -/
theorem back_eq_evalM_inv {ι : Type} {w : ThermalScale ι} {X : ThermalReg w} (V : X ⇝ X) (k : ι)
    (p : Port J K f) (rel : X k ≃ P') (G : (Matrix P' P' (Puiseux J K))ˣ)
    (h : p.Absolute G.val) (h' : p.Absolute G.inv)
    (hV : V.mat k = (p.evalM G.val).submatrix rel rel) :
    V.back k = (p.evalM G.inv).submatrix rel rel :=
  eq_evalM_inv_of_mul_eq_one p rel G h h' hV (V.ok.forward k)

end
end SectionConjecture.LogBound.FullRows
