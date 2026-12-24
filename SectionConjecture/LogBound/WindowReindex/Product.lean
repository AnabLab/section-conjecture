import SectionConjecture.LogBound.WindowReindex.Gate

/-!
# Two passive steps as one gate

Lemma 22.1 (`lem:compile5`). Composition uses the same full
array and adds the two local costs, once in each direction.
This allows the final pair on the arc to follow the input
relabelling in a single compiled gate.
-/

namespace SectionConjecture.LogBound.WindowReindex

noncomputable section
open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation
open PadicSchanuel.LocalWeights PadicSchanuel.LatticeGeometry
open OAI.Analysis Schanuel.ShiftedLattice
open Matrix Filter
open scoped Classical ValuedScan
open PeriodBounds Schanuel.Circuit SmallSpaces

open scoped Kronecker
open ValuedAction

variable [HasFullValueGroup] {ι : Type} {W : ValuedEnvironment ι} {R : Reg ι}
    (D G : Gate W R)

/-- Perform G first and then D on the same register. -/
def product : Gate W R where
  matrix i := D.matrix i * G.matrix i
  bounds := by
    obtain ⟨c, hc, hc'⟩ := D.bounds
    obtain ⟨d, hd, hd'⟩ := G.bounds
    refine ⟨c + d, ?_, ?_⟩
    · filter_upwards [hc, hd] with i hi hj
      rw [add_div]
      exact hi.mul hj
    · filter_upwards [hc', hd'] with i hi hj
      rw [add_comm, add_div]
      exact hj.mul hi

variable [ValuedLatticeLaws]

/-- The gate acts by the composite on the entire component. -/
theorem action (x : ValuedOriginComponent W R) :
    (product D G).act x = D.act (G.act x) := by
  apply Component.ext
  rw [Gate.value, Gate.value, Gate.value, ValuedLattice.push_push]
  rfl

/-- Carry along the same passive factor through both steps. -/
theorem passive_product (F : Reg ι) (x : ValuedOriginComponent W (F.prod R)) :
    ((product D G).passive F).act x = (D.passive F).act ((G.passive F).act x) := by
  rw [← action]
  apply Component.ext
  rw [Gate.value, Gate.value]
  apply ValuedLattice.push_congr
  refine .of_forall fun i => ?_
  change (1 : Matrix (F i) (F i) ℂ) ⊗ₖ (D.mat i * G.mat i) =
    ((1 : Matrix (F i) (F i) ℂ) ⊗ₖ D.mat i) * ((1 : Matrix (F i) (F i) ℂ) ⊗ₖ G.mat i)
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]

end
end SectionConjecture.LogBound.WindowReindex
