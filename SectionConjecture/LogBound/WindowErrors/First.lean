import SectionConjecture.LogBound.WindowErrors.Local

/-!
# The first replacement for the actual compiled programs

Section 23.8 after Lemma 22.1 (`lem:compile5`). The full
errors may vary by marking and are paid just once. Arbitrary
enumerations of all pairs of markings and windows are allowed.
-/

namespace SectionConjecture.LogBound.WindowErrors

noncomputable section
open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation Schanuel.Pairing Schanuel.ShiftedLattice
open PadicSchanuel.LocalWeights PadicSchanuel.LatticeGeometry
open Schanuel.Window (belt rack)
open ValuedAction
open ValuedScan (scan)
open Flags Volume OperandTests
open scoped Classical ValuedScan

attribute [local instance] Operands.lattice Operands.book Operands.metric Operands.priced
variable [HasFullValueGroup] [ValuedLatticeLaws]
    {α : Type} {u v : Term α} {P : ℕ} [NeZero P]

namespace Local

attribute [local instance] nonzero
variable {n r : ℕ} {R σ : ℝ}
    (a : Fin r → Local u v P) (e : Fin n ≃ Fin r × Fin P)
    (hn : 0 < n) (hr : 0 < R)

/-- Local programs with the same terms and P on the full sample. -/
def list (k : Fin n) := (a (e k).1).entry (e k).2

/-- The actual endpoints, before replacing the two full arrays. -/
def points (x y : ∀ j, (a j).full) :
    OperandTests.Points (ValuedWindow.operands (fun k => (list a e k).forward) hn hr) where
  x k := (a (e k).1).left (x (e k).1) (e k).2
  y k := (a (e k).1).right (y (e k).1) (e k).2

/-- Put the whole-array bounds into Change.first. -/
theorem first (x y : ∀ j, (a j).full)
    (hx : ∑ j, dist (x j) ((a j).output u) ^ 2 ≤ r * (σ * R) ^ 2)
    (hy : ∑ j, dist (y j) ((a j).output v) ^ 2 ≤ r * (σ * R) ^ 2) :
    (points a e hn hr x y).Close (compiled _) σ := by
  refine close e _ _ _ _ ?_ ?_ hx hy
  · intro j
    let D : Fin r × Fin P → ℝ := fun z =>
      dist ((a z.1).left (x z.1) z.2) ((a z.1).entry z.2).forward.x
    change rms (fun i => D (e (e.symm (j, i)))) ≤ dist (x j) ((a j).output u)
    simp only [e.apply_symm_apply]
    exact (a j).left_rms (x j)
  · intro j
    let D : Fin r × Fin P → ℝ := fun z =>
      dist ((a z.1).right (y z.1) z.2) ((a z.1).entry z.2).forward.y
    change rms (fun i => D (e (e.symm (j, i)))) ≤ dist (y j) ((a j).output v)
    simp only [e.apply_symm_apply]
    exact (a j).right_rms (y j)

end Local

end
end SectionConjecture.LogBound.WindowErrors
