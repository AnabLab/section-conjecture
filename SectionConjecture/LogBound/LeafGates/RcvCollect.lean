import SectionConjecture.LogBound.LeafGates.Register
import SectionConjecture.LogBound.FullRows.LeafMatched

/-!
# Collected arithmetic pages at two receiver tuples

Proof-InternalSpecialization §1, trwindow 209–221. At a fixed sample
the same leaf is read in two sets of variables. Every tagged factor
converges and agrees there, so the whole page converges and agrees.
The page index, including any passive registers, is unchanged.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LeafGates

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit
open HodgeBounds VolumeComparison Groups Matrix LeafPlacement Puiseux
open scoped Alphabet Kronecker

variable [Digit] {ι : Type} {P : SeedTable} {X : Type} [PeriodBounds.Alphabet X]
    {p : Pile} (K : ArithmeticPlans ι) (i : ι)
    {J L F E W : Type} [Fintype J] [Fintype L] [Field F] [Field E]
    [NormedField W] [CompleteSpace W]

/-- The receiver comparison through every known factor, shot,
tensor product and rearrangement of the same page. -/
theorem evalM_collect_of_tags (σ : F →+* W) (τ : E →+* W) (y : J → W) (z : L → W)
    (g : Tags K i P (Puiseux J F)) (h : Tags K i P (Puiseux L E))
    (x : SeedLeaf P X p)
    (hg : ∀ j, AbsoluteM σ y (g j).val)
    (hh : ∀ j, AbsoluteM τ z (h j).val)
    (he : ∀ j, evalM σ y (g j).val = evalM τ z (h j).val) :
    AbsoluteM σ y (collect K i g x).val ∧
    AbsoluteM τ z (collect K i h x).val ∧
    evalM σ y (collect K i g x).val = evalM τ z (collect K i h x).val := by
  induction x with
  | known =>
    rw [collect, collect]
    refine ⟨absoluteM_one, absoluteM_one, ?_⟩
    rw [Units.val_one, Units.val_one, Puiseux.evalM_one, Puiseux.evalM_one]
  | shot j e =>
    rw [collect, collect, glReindex_val, glReindex_val, Matrix.reindex_apply,
      Matrix.reindex_apply]
    refine ⟨fun a b => hg j _ _, fun a b => hh j _ _, ?_⟩
    ext a b
    rw [Puiseux.evalM_apply, Puiseux.evalM_apply, Matrix.submatrix_apply,
      Matrix.submatrix_apply]
    exact congrFun (congrFun (he j) _) _
  | tensor a b ha hb =>
    obtain ⟨ga, ha', ea⟩ := ha
    obtain ⟨gb, hb', eb⟩ := hb
    have e1 : evalM σ y ((collect K i g a).val ⊗ₖ (collect K i g b).val) =
        evalM τ z ((collect K i h a).val ⊗ₖ (collect K i h b).val) := by
      rw [Puiseux.evalM_kron ga gb, Puiseux.evalM_kron ha' hb', ea, eb]
    rw [collect, collect, glReindex_val, glReindex_val, glTens_val, glTens_val,
      Matrix.reindex_apply, Matrix.reindex_apply]
    refine ⟨fun c d => (ga.kron gb) _ _, fun c d => (ha'.kron hb') _ _, ?_⟩
    ext c d
    rw [Puiseux.evalM_apply, Puiseux.evalM_apply, Matrix.submatrix_apply,
      Matrix.submatrix_apply]
    exact congrFun (congrFun e1 _) _
  | perm e a ha =>
    obtain ⟨ga, ha', ea⟩ := ha
    rw [collect, collect, glReindex_val, glReindex_val, Matrix.reindex_apply,
      Matrix.reindex_apply]
    refine ⟨fun c d => ga _ _, fun c d => ha' _ _, ?_⟩
    ext c d
    rw [Puiseux.evalM_apply, Puiseux.evalM_apply, Matrix.submatrix_apply,
      Matrix.submatrix_apply]
    exact congrFun (congrFun ea _) _

end
end SectionConjecture.LogBound.LeafGates
