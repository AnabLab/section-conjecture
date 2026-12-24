import SectionConjecture.LogBound.WindowErrors.Arch

/-!
# The second replacement in a common phase

Section 23.8 after Lemma 22.1 (`lem:compile5`). The complex
errors are summed over markings and windows. The enumeration
can differ from the one used at the receiving place.
-/

namespace SectionConjecture.LogBound.WindowErrors

noncomputable section
open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation Schanuel.Pairing Schanuel.Window
open Schanuel.Circuit Schanuel.ShiftedLattice
open Flags Volume OperandTests
open scoped Classical

attribute [local instance] Operands.lattice Operands.book Operands.metric Operands.priced
variable [Presentation.Sound] {α : Type} {u v : Term α} {P : ℕ} [NeZero P]

namespace Arch

attribute [local instance] nonzero
variable {n r : ℕ} {R σ : ℝ}
    (a : Fin r → Arch u v P) (e : Fin n ≃ Fin r × Fin P)
    (hn : 0 < n) (hr : 0 < R)

/-- All the readings of the complex terms at the given phase. -/
def list (k : Fin n) := (a (e k).1).entry (e k).2

/-- The endpoints projected from the full arrays at this phase. -/
def points (x y : ∀ j, (a j).full) :
    OperandTests.Points (WindowPrice.operands (fun k => (list a e k).forward) hn hr) where
  x k := (a (e k).1).left (x (e k).1) (e k).2
  y k := (a (e k).1).right (y (e k).1) (e k).2

variable [HasCellAction]

/-- Pay the compilation errors in Change.second directly from the full arrays. -/
theorem second (x y : ∀ j, (a j).full)
    (hx : ∑ j, dist ((a j).output u) (x j) ^ 2 ≤ r * (σ * R) ^ 2)
    (hy : ∑ j, dist ((a j).output v) (y j) ^ 2 ≤ r * (σ * R) ^ 2) :
    (compiled _).Close (points a e hn hr x y) σ := by
  refine close e _ _ _ _ ?_ ?_ hx hy
  · intro j
    let D : Fin r × Fin P → ℝ := fun z =>
      dist ((a z.1).entry z.2).forward.x ((a z.1).left (x z.1) z.2)
    change rms (fun i => D (e (e.symm (j, i)))) ≤ dist ((a j).output u) (x j)
    simp only [e.apply_symm_apply]
    exact (a j).left_rms (x j)
  · intro j
    let D : Fin r × Fin P → ℝ := fun z =>
      dist ((a z.1).entry z.2).forward.y ((a z.1).right (y z.1) z.2)
    change rms (fun i => D (e (e.symm (j, i)))) ≤ dist ((a j).output v) (y j)
    simp only [e.apply_symm_apply]
    exact (a j).right_rms (y j)

end Arch

end
end SectionConjecture.LogBound.WindowErrors
