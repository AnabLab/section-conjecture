import SectionConjecture.LogBound.WindowPrice.Price
import SectionConjecture.LogBound.Volume.Pivots

/-!
# The actual pivot list for one ordering of the windows

Lemma 22.2 (`lem:pivot`), equation (22.2) `eq:tworows`, §23.7.
The index counts the whole list of lifts, markings and windows.
The multiplier uses the number of windows only.
-/

open Matrix

namespace SectionConjecture.LogBound.WindowPrice

noncomputable section

open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation Schanuel.Pairing Schanuel.ShiftedLattice
open OAI.Analysis Filter Topology
open scoped Classical

open Output Output.Family Scored

variable {ι α : Type} {W : Env ι} {R : Reg ι} {u v : Term α}

open Volume
variable [Presentation.Sound] {p r : ℝ} {n : ℕ}

/-- Lattice operands attached to the whole list of window readings at
signal scale `r`. The local lattice can vary with the position. -/
def operands (a : Fin n → Reading u v p) (hn : 0 < n) (hr : 0 < r) : Operands n where
  pos := hn
  R := r
  positive := hr
  X i := Cell (a i).W (a i).T
  x i := (a i).x
  y i := (a i).y

/-- The two real prices for each entry, at raw strike `t`. -/
def prices (a : Fin n → Reading u v p) (t : ℝ) : Terms n where
  plus i := (a i).positive t
  minus i := (a i).negative t

variable (a : Fin n → Reading u v p) (hn : 0 < n) (hr : 0 < r)

/-- Realize the complete pivot condition from the internal limits alone.
The same row multiplier is used at every entry, with raw strike `r * q`. -/
theorem pivots (hp : 0 < p) (q : ℝ) (h : ∀ i, (a i).Converges (r * q)) :
    (prices a (r * q)).Pivots (operands a hn hr) (weight u v p) q :=
  fun i => (a i).formula (r * q) hp (h i)

/-- The geometric mean increment is the difference of the two scores,
normalized by the signal scale and restored by the row multiplier. -/
theorem mean (hp : 0 < p) (q : ℝ) (h : ∀ i, (a i).Converges (r * q)) :
    (operands a hn hr).increment.F q =
      weight u v p * (score r (prices a (r * q)).plus - score r (prices a (r * q)).minus) :=
  (pivots a hn hr hp q h).formula

end
end SectionConjecture.LogBound.WindowPrice
