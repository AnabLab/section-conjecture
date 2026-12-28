import SectionConjecture.LogBound.LeafGates.Register
import SectionConjecture.LogBound.InternalSheets.Holo

/-!
# Holomorphic entries on a collected page

Trmean 37–109 and trmark 119–145. All shots vary on a single
analytic graph. The register permutations stay fixed.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LeafGates

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit
open HodgeBounds VolumeComparison Groups Matrix LeafPlacement InternalSheets
open scoped Alphabet Kronecker

variable [Digit] {ι : Type} {P : SeedTable} {X : Type} [PeriodBounds.Alphabet X]
    {p : Pile} (K : ArithmeticPlans ι) (i : ι)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set E}

/-- Holomorphic entries of the individual shots give holomorphic
entries of the whole unit in the original register order. -/
theorem holo_collect (f : E → Tags K i P ℂ) (x : SeedLeaf P X p)
    (h : ∀ j, Holo U fun z => (f z j).val) :
    Holo U fun z => (collect K i (f z) x).val := by
  induction x with
  | known =>
    simp only [collect, Units.val_one]
    exact Holo.const 1
  | shot j e =>
    intro a b
    simp only [collect, glReindex_val, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact h j _ _
  | tensor a b ha hb =>
    intro c d
    simp only [collect, glReindex_val, glTens_val, Matrix.reindex_apply,
      Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
    exact (ha _ _).mul (hb _ _)
  | perm e a ha =>
    intro c d
    simp only [collect, glReindex_val, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact ha _ _

end
end SectionConjecture.LogBound.LeafGates
