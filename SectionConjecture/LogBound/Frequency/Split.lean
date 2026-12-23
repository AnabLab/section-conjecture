import SectionConjecture.LogBound.Gain.Cut
import OAI.NumberTheory.Transcendence.Schanuel.Window.Scan

/-!
# The signed cut on the frequency coordinates of [S]

Equation (22.1) `eq:sign5`. The passive register can vary with the
cloud index. Take the exact suffix and first-block maps of [S],
with their adjoints as the two splittings.
-/

open Matrix

namespace SectionConjecture.LogBound.Frequency

noncomputable section

open OAI.NumberTheory.Transcendence
open Schanuel Schanuel.Presentation Schanuel.Window Filter
open scoped Kronecker

variable {ι : Type} {P : ℕ} [NeZero P] (p : Fin P)
  (m : ι → ℕ) [∀ i, NeZero (m i)]

variable (X : Presentation.Frame ι)

/-- The full belt, its nonpast suffix, and the present rack. -/
def split : Gain.Cut ((belt P m).toFrame.prod X) ((aisle p m).toFrame.prod X)
    ((rack m).toFrame.prod X) where
  r := blot p m X
  n i := (blot p m X i)ᴴ
  s i := (Window.read p m X i)ᴴ
  m := Window.read p m X
  nr := blot_iso p m X
  ms := read_epi p m X

/-- Reading the present uses the actual interval of frequency coordinates. -/
theorem project (i : ι) :
    (split p m X).read i = rd (port p (m i)) ⊗ₖ (1 : Matrix (X i) (X i) ℂ) := by
  change Window.read p m X i * (blot p m X i)ᴴ = _
  rw [Window.read, blot, conjTranspose_kronecker, ← mul_kronecker_mul, see_cut,
    conjTranspose_one, Matrix.one_mul]

/-- Inclusion of the present is adjoint to reading it. -/
theorem include_eq (i : ι) :
    (split p m X).embed i = ((split p m X).read i)ᴴ := by
  rw [Gain.Cut.read, Gain.Cut.embed, conjTranspose_mul]
  dsimp only [split]
  rw [conjTranspose_conjTranspose]

/-- The second fill is the orthogonal projection onto the suffix. -/
theorem nonpast (i : ι) :
    (split p m X).nonpast i =
      (cut p (m i) * (cut p (m i))ᴴ) ⊗ₖ (1 : Matrix (X i) (X i) ℂ) := by
  change blot p m X i * (blot p m X i)ᴴ = _
  rw [blot, conjTranspose_kronecker, ← mul_kronecker_mul, conjTranspose_one, Matrix.one_mul]

/-- The first fill removes exactly the present from the nonpast. -/
theorem future (i : ι) :
    (split p m X).future i = (split p m X).nonpast i -
      (split p m X).embed i * (split p m X).read i := by
  rw [Gain.Cut.future, Gain.Cut.tail, Gain.Cut.nonpast, Gain.Cut.embed, Gain.Cut.read,
    Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_assoc, Matrix.mul_assoc]

end
end SectionConjecture.LogBound.Frequency
