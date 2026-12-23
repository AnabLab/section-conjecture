import SectionConjecture.LogBound.ValuedWindow.Reading
import SectionConjecture.LogBound.WindowPrice.Price
import SectionConjecture.LogBound.Volume.Pivots

/-!
# A real signed difference for every receiver window

Lemma 22.2 (`lem:pivot`), equation (22.2) at the finite place.
Use the same multiplier as for the complex prices. The factor is
independent of the strike and of the window index.
-/

open Matrix

namespace SectionConjecture.LogBound.ValuedWindow

noncomputable section

open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation Schanuel.Pairing Schanuel.ShiftedLattice
open OAI.Analysis Filter Topology
open scoped Classical

open PadicSchanuel.LocalWeights PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
open Output (pair)
open Output.Family (weight)
open ValuedOutput Scored
open WindowPrice (Gates gate gate_surj weight_bump)

variable [HasFullValueGroup]

variable {ι α : Type} {W : ValuedEnvironment ι} {R : Reg ι} {u v : Term α}

variable {p : ℝ}

namespace Reading

variable [ValuedLatticeLaws] (a : Reading u v p) (q : ℝ)

/-- The scored positive program at its actual threshold. -/
def plus := (strike a.S q).plus a.L a.block

/-- The scored negative program uses just the internal gates. -/
def minus := (strike a.S q).minus

/-- The signed increase is the limit of differences on the same cloud. -/
theorem difference :
    Tendsto (fun i => weight u v p * (a.plus q i - a.minus q i)) a.W.U
      (𝓝 (a.increment q)) := by
  have h := (strike a.S q).tendsto a.L a.block p _ (a.image q).symm
  rw [weight_bump] at h
  exact h

end Reading

open Volume
variable [ValuedLatticeLaws] {n : ℕ} {r : ℝ}

/-- Lattice operands attached to the whole list of window readings at
signal scale `r`. The local lattice can vary with the position. -/
def operands (a : Fin n → Reading u v p) (hn : 0 < n) (hr : 0 < r) : Operands n where
  pos := hn
  R := r
  positive := hr
  X i := ValuedOriginComponent (a i).W (a i).T
  x i := (a i).x
  y i := (a i).y

end
end SectionConjecture.LogBound.ValuedWindow
