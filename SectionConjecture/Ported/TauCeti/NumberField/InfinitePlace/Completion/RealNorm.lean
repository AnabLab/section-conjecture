/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import SectionConjecture.Ported.TauCeti.NumberField.InfinitePlace.Completion.Extension
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.Complex

/-!
# The local norm at infinity over a real place

Ported from the TauCetiProject/TauCeti repository at
`e4721ea70b3301070d39323ed3a4791b423c9e3b`, file
`TauCeti/NumberTheory/NumberField/InfinitePlace/Completion/Norm.lean`.
Only the formulas over a real place and their prerequisites are included.
-/

public noncomputable section

open NumberField NumberField.ComplexEmbedding ComplexConjugate
open scoped NumberField.LiesOver

namespace NumberField.InfinitePlace.Completion

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {v : InfinitePlace K}
  {w : InfinitePlace L} [w.LiesOver v]

/-- At an unramified place every element of `L_w` comes from `K_v`, and its norm is that
element. -/
private theorem exists_algebraMap_eq_and_norm_eq (h : w.IsUnramified K) (y : w.Completion) :
    ∃ a : v.Completion, algebraMap v.Completion w.Completion a = y ∧
      Algebra.norm v.Completion y = a := by
  obtain ⟨a, rfl⟩ :=
    (Module.Free.bijective_algebraMap_of_finrank_eq_one (h.finrank_eq_one v)).2 y
  exact ⟨a, rfl, by rw [Algebra.norm_algebraMap, h.finrank_eq_one v, pow_one]⟩

/-- **The local norm at an unramified infinite place.** If `w.embedding` extends `v.embedding`,
the norm `N_{L_w/K_v}` is the identity when read in `ℂ` through the extension embeddings. -/
theorem extensionEmbedding_norm_of_isUnramified (h : w.IsUnramified K)
    [ComplexEmbedding.LiesOver w.embedding v.embedding] (y : w.Completion) :
    extensionEmbedding v (Algebra.norm v.Completion y) = extensionEmbedding w y := by
  obtain ⟨a, rfl, ha⟩ := exists_algebraMap_eq_and_norm_eq (v := v) h y
  have := liesOver_extensionEmbedding w v
  rw [ha, liesOver_extensionEmbedding_apply]

/-- **The local norm at a real place over a real place** is the identity of `ℝ`, read through
the real extension embeddings. -/
theorem extensionEmbeddingOfIsReal_norm_of_isReal (hv : v.IsReal) (hw : w.IsReal)
    (y : w.Completion) :
    extensionEmbeddingOfIsReal hv (Algebra.norm v.Completion y) =
      extensionEmbeddingOfIsReal hw y := by
  have := LiesOver.embedding_liesOver_of_isReal w hv
  exact_mod_cast (extensionEmbeddingOfIsReal_apply hv _).trans
    ((extensionEmbedding_norm_of_isUnramified (hw.isUnramified (k := K)) y).trans
      (extensionEmbeddingOfIsReal_apply hw y).symm)

/-- **The local norm at a complex place over a real place** is `z ↦ |z|²`, read through the
extension embeddings `K_v → ℝ` and `L_w → ℂ`. -/
theorem extensionEmbeddingOfIsReal_norm_of_isRamified (h : w.IsRamified K) (hv : v.IsReal)
    (y : w.Completion) :
    extensionEmbeddingOfIsReal hv (Algebra.norm v.Completion y) =
      Complex.normSq (extensionEmbedding w y) := by
  have := LiesOver.extensionEmbedding_liesOver_of_isReal w hv
  rw [Algebra.norm_eq_of_equiv_equiv (ringEquivRealOfIsReal hv)
      (ringEquivComplexOfIsComplex h.isComplex) (by ext; simp) y,
    ← ringEquivRealOfIsReal_apply, RingEquiv.apply_symm_apply, ringEquivComplexOfIsComplex_apply,
    Algebra.norm_complex_apply]

end NumberField.InfinitePlace.Completion
