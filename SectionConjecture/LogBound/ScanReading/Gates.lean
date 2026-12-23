import SectionConjecture.LogBound.Frequency.Gates
import SectionConjecture.LogBound.WindowPrice.Gates

/-!
# Insert the actual cutoffs in a scored window

Equations (22.1)–(22.3). Both sides use the same frequency window.
Changing the index of that window changes only the two projections.
In particular the last gates remain independent of the window.
-/

open Matrix

namespace SectionConjecture.LogBound.ScanReading

noncomputable section

open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation Schanuel.Pairing Schanuel.Window
open Schanuel.Circuit Schanuel.ShiftedLattice Filter
open Output (pair)
open WindowPrice (Gates gate gate_surj)
open scoped Kronecker Classical

variable {ι α : Type} {P : ℕ} [NeZero P] {u v : Term α} (p : Fin P)
  {m : ι → ℕ} [∀ i, NeZero (m i)]

/-- The passive last gate extended over every frequency. -/
def replicate {Y : Type} [Fintype Y] [DecidableEq Y] (N : ℕ) (L : (Matrix Y Y ℂ)ˣ) :
    (Matrix (Fin N × Y) (Fin N × Y) ℂ)ˣ where
  val := 1 ⊗ₖ L.val
  inv := 1 ⊗ₖ L.inv
  val_inv := by rw [← mul_kronecker_mul, L.val_inv, Matrix.one_mul, one_kronecker_one]
  inv_val := by rw [← mul_kronecker_mul, L.inv_val, Matrix.one_mul, one_kronecker_one]

variable {X : Reg ι}

/-- One gate for each operand, independent of the window. -/
def gates (P : ℕ) [NeZero P] (m : ι → ℕ) [∀ i, NeZero (m i)]
    (L : Gates X) : Gates ((belt P m).prod X) :=
  fun i b => replicate (P * m i) (L i b)

/-- Exactly the two diagonal blocks of the fill matrix in (22.3). -/
def fills (m : ι → ℕ) [∀ i, NeZero (m i)] (X : Reg ι) (i : ι) :
    Bool → Matrix ((belt P m) i × X i) ((belt P m) i × X i) ℂ
  | false => (Frequency.split p m X).future i
  | true => (Frequency.split p m X).nonpast i

/-- Exact commutation for the two passive last gates, before taking a limit. -/
theorem intertwine (L : Gates X) (i : ι) (b : Bool) :
    fills p m X i b * (gates P m L i b).val =
      (gates P m L i b).val * fills p m X i b := by
  have e := Frequency.align p m X i (Frequency.passive (L i false).val)
    (Frequency.passive (L i true).val)
  cases b
  · exact e.1
  · exact e.2

end
end SectionConjecture.LogBound.ScanReading
