import SectionConjecture.LogBound.ValuedGain.Common
import SectionConjecture.LogBound.Gain.Restore

/-!
# Restore the two last gates in the valued lattice

Equations (22.1)–(22.3). Use the same four-input map
`Gain.Cut.restored` at the finite place. The two extra columns
come from independent bounds, with the future and nonpast
projectors in their respective row blocks.
-/

open Matrix

namespace SectionConjecture.LogBound.ValuedGain

noncomputable section

open OAI.NumberTheory.Transcendence
open Schanuel Schanuel.Presentation Schanuel.ShiftedLattice Filter
open PadicSchanuel.LocalWeights PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
open OAI.Analysis
open Gain (Cut)
open scoped Classical

variable [HasFullValueGroup] {ι : Type} {W : ValuedEnvironment ι} {d : Bulk ι}
  {X Y Z A B X' Y' A' : Frame ι} [ValuedLatticeLaws]

open Gain (upper)

variable (c : Cut X Y A) (e : Cut X' Y' A')
variable (x b : ValuedLattice W d X) (y a : ValuedLattice W d X') (D : Mats X X')

/-- The four columns of the filled output. The shear acts on the second
operand only, and neither independent fill reaches the first present. -/
theorem pair_le (z : ValuedLattice W d (X.sum X')) :
    pair c e x b y a D ≤ z ↔
      (x.Arrow z (fun _ => fromRows 1 0) ∧ y.Arrow z (fun i => fromRows (D i) 1)) ∧
      (b.Arrow z (fun i => fromRows (c.future i) 0) ∧
        a.Arrow z (fun i => fromRows 0 (e.nonpast i))) := by
  rw [pair, filled, moved, ValuedLattice.merge_le, ValuedLattice.push_le]
  unfold upper
  simp only [← fromCols_fromRows_eq_fromBlocks, ValuedLattice.arrow_cols, ValuedLattice.merge_arrow,
    fromRows_mul, Matrix.one_mul, Matrix.zero_mul]
  tauto

/-- The successive merge construction is exactly the full image used in (22.1). -/
theorem action_eq :
    ((x.sum y).sum (b.sum a)).push _ (c.action e D) (c.action_surj e D) =
      pair c e x b y a D := by
  apply eq_of_forall_ge_iff
  intro z
  rw [pair_le, ValuedLattice.push_le]
  unfold Gain.Cut.action upper
  simp only [← fromCols_fromRows_eq_fromBlocks, ValuedLattice.arrow_cols]

variable (L : Mats X X) (K : Mats X' X') (hL : ∀ i, Surj (L i)) (hK : ∀ i, Surj (K i))

include hL hK in
/-- Restoring the last gates before the two fills agrees exactly with
the four-input image. -/
theorem restored_image :
    ((x.sum y).sum (b.sum a)).push _ (c.restored e D L K) (c.restored_surj e D L K hL hK) =
      pair c e (x.push X L hL) (b.push X L hL) (y.push X' K hK) (a.push X' K hK) D := by
  rw [← action_eq, ValuedLattice.sum_push, ValuedLattice.sum_push,
    ValuedLattice.sum_push, ValuedLattice.push_push]
  rfl

include hL hK in
/-- To read the volume, the final ordering of the output coordinates
may be chosen to match the scored rows. -/
theorem volume_image (s : ∀ i, (X.sum X') i ≃ Z i)
    (M : Mats Z ((X.sum X').sum (X.sum X'))) (hM : ∀ i, Surj (M i))
    (eq : ∀ᶠ i in W.U, M i = (c.restored e D L K i).submatrix (s i).symm id) :
    vol (((x.sum y).sum (b.sum a)).push Z M hM) =
      vol (pair c e (x.push X L hL) (b.push X L hL) (y.push X' K hK) (a.push X' K hK) D) := by
  rw [← restored_image c e x b y a D L K hL hK,
    ← ValuedLattice.vol_reindex _ Z s, ValuedLattice.reindex,
    ValuedLattice.push_push]
  apply congrArg vol
  apply ValuedLattice.push_congr
  exact eq.mono fun i hi => by rw [Equiv.pmat_mul, hi]

end
end SectionConjecture.LogBound.ValuedGain
