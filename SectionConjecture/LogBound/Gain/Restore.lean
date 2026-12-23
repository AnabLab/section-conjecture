import SectionConjecture.LogBound.Gain.Action

/-!
# Restoring the last gates in the four-input action

Equations (22.1) `eq:sign5` and (22.2) `eq:tworows`.
Move the last gates through the two different projectors, and allow
a separate permutation of the output coordinates. Everything here
is at the level of the presentation lattice.
-/

open Matrix

namespace SectionConjecture.LogBound.Gain

noncomputable section

open OAI.NumberTheory.Transcendence
open Schanuel Schanuel.Presentation Schanuel.ShiftedLattice Filter
open OAI.Analysis
open scoped Classical

variable {ι : Type} {W : Env ι} {d : Bulk ι} {X Y Z A B X' Y' A' : Frame ι} [Presentation.Sound]

namespace Cut

variable (c : Cut X Y A) (e : Cut X' Y' A')
variable (x b : Lat W d X) (y a : Lat W d X') (D : Mats X X')
variable (L : Mats X X) (K : Mats X' X') (hL : ∀ i, Surj (L i)) (hK : ∀ i, Surj (K i))

/-- The last gates act independently on the two inputs. -/
def gates : Mats (X.sum X') (X.sum X') := fun i =>
  fromBlocks (L i) 0 0 (K i)

/-- Matrix on the original four inputs after restoring the last gates.
The fills keep separate coordinates throughout. -/
def restored : Mats (X.sum X') ((X.sum X').sum (X.sum X')) := fun i =>
  c.action e D i * fromBlocks (gates L K i) 0 0 (gates L K i)

omit [Presentation.Sound] in
/-- Surjectivity survives restoration independently of the projectors. -/
theorem restored_surj (hL : ∀ i, Surj (L i)) (hK : ∀ i, Surj (K i)) (i : ι) :
    Surj (c.restored e D L K i) :=
  (c.action_surj e D i).mul (((hL i).blocks (hK i)).blocks ((hL i).blocks (hK i)))

omit [Presentation.Sound] in
/-- The upper triangular block sees the two last gates. The fill block
uses the separate intertwining identities of the two projectors. -/
theorem restored_eq (P : Mats X X) (N : Mats X' X') (i : ι)
    (h : c.future i * L i = L i * P i) (k : e.nonpast i * K i = K i * N i) :
    c.restored e D L K i =
      fromCols (fromBlocks (L i) (D i * K i) 0 (K i))
        (fromBlocks (L i * P i) 0 0 (K i * N i)) := by
  simp [restored, action, upper, gates, fromCols_mul_fromBlocks, fromBlocks_multiply, h, k]

include hL hK in
/-- Restoring the last gates before the two fills agrees exactly with
the four-input image. -/
theorem restored_image :
    ((x.sum y).sum (b.sum a)).push _ (c.restored e D L K) (c.restored_surj e D L K hL hK) =
      c.pair e (x.push X L hL) (b.push X L hL) (y.push X' K hK) (a.push X' K hK) D := by
  rw [← action_eq, Lat.sum_push, Lat.sum_push, Lat.sum_push, Lat.push_push]
  rfl

include hL hK in
/-- To read the volume, the final ordering of the output coordinates
may be chosen to match the scored rows. -/
theorem volume_image (s : ∀ i, (X.sum X') i ≃ Z i)
    (M : Mats Z ((X.sum X').sum (X.sum X'))) (hM : ∀ i, Surj (M i))
    (eq : ∀ᶠ i in W.U, M i = (c.restored e D L K i).submatrix (s i).symm id) :
    vol (((x.sum y).sum (b.sum a)).push Z M hM) =
      vol (c.pair e (x.push X L hL) (b.push X L hL) (y.push X' K hK) (a.push X' K hK) D) := by
  rw [← c.restored_image e x b y a D L K hL hK, ← Lat.vol_reindex _ Z s, Lat.reindex,
    Lat.push_push]
  apply congrArg vol
  apply Lat.push_congr
  exact eq.mono fun i hi => by rw [Equiv.pmat_mul, hi]

end Cut

end
end SectionConjecture.LogBound.Gain
