/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import SectionConjecture.Ported.TauCeti.NumberField.InfinitePlace.Completion.Extension
public import TauCeti.RingTheory.Norm.Units
import TauCeti.FieldTheory.IsRealClosed.Real

/-!
# Positive units at infinity are powers

Ported from the TauCetiProject/TauCeti repository at
`e4721ea70b3301070d39323ed3a4791b423c9e3b`, file
`TauCeti/NumberTheory/NumberField/InfinitePlace/Completion/Norm.lean`.
Only the power lemma is needed for semilocal norms.
-/

public section

open NumberField NumberField.ComplexEmbedding ComplexConjugate
open scoped NumberField.LiesOver

namespace NumberField.InfinitePlace.Completion

variable {K : Type*} [Field K] {w : InfinitePlace K}

/-- **Units of an archimedean completion that are positive at a real place are `n`-th powers.**
At a real place this is the existence of real `n`-th roots of positive numbers; at a complex place
every unit is an `n`-th power. -/
theorem mem_range_powMonoidHom {n : ℕ} (hn : n ≠ 0) (y : w.Completionˣ)
    (hy : ∀ hw : w.IsReal, 0 < extensionEmbeddingOfIsReal hw y) :
    y ∈ (powMonoidHom n : w.Completionˣ →* w.Completionˣ).range := by
  by_cases hw : w.IsReal
  · let e := ringEquivRealOfIsReal hw
    have hpos : 0 < e y := by simpa [e] using hy hw
    obtain ⟨r, hr⟩ := IsRealClosed.exists_eq_pow_of_nonneg hpos.le hn
    have ht0 : e.symm r ≠ 0 :=
      (map_ne_zero e.symm).2 fun h ↦ hpos.ne' (by rw [hr, h, zero_pow hn])
    refine ⟨Units.mk0 _ ht0, Units.ext ?_⟩
    rw [powMonoidHom_apply, Units.val_pow_eq_pow_val, Units.val_mk0, ← map_pow, ← hr,
      RingEquiv.symm_apply_apply]
  · let e := ringEquivComplexOfIsComplex (not_isReal_iff_isComplex.mp hw)
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (e y) (Nat.pos_of_ne_zero hn)
    have hz0 : e.symm z ≠ 0 := by
      refine (map_ne_zero e.symm).2 fun h ↦ ?_
      rw [h, zero_pow hn] at hz
      exact (map_ne_zero e).2 y.ne_zero hz.symm
    refine ⟨Units.mk0 _ hz0, Units.ext ?_⟩
    rw [powMonoidHom_apply, Units.val_pow_eq_pow_val, Units.val_mk0, ← map_pow, hz,
      RingEquiv.symm_apply_apply]

end NumberField.InfinitePlace.Completion
