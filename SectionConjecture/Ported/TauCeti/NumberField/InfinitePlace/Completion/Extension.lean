/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Completion.Ramification
public import SectionConjecture.Ported.TauCeti.NumberField.InfinitePlace.Completion.DecompositionGroup
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic

/-!
# Towers of archimedean completions

Ported from the TauCetiProject/TauCeti repository at
`e4721ea70b3301070d39323ed3a4791b423c9e3b`, file
`TauCeti/NumberTheory/NumberField/InfinitePlace/Completion/Extension.lean`.
This excerpt uses implicit arguments for the pinned completion maps. It includes
transitivity of lying over and the indexing equivalence from
`TauCeti/NumberTheory/NumberField/InfinitePlace/Basic.lean` and
`TauCeti/NumberTheory/NumberField/InfinitePlace/Tower.lean` at the same commit.
-/

public section
noncomputable section

open NumberField
open scoped NumberField.LiesOver

namespace NumberField.InfinitePlace

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- A place indexed by the places above `v` carries its proof of lying over `v` as an instance. -/
instance instLiesOverSubtype (v : InfinitePlace K)
    (w : {w : InfinitePlace L // w.LiesOver v}) : w.1.LiesOver v := w.2

/-- A completed extension at an infinite place is finite dimensional: its degree is one or two. -/
instance (v : InfinitePlace K) (w : InfinitePlace L) [w.LiesOver v] :
    FiniteDimensional v.Completion w.Completion := by
  apply Module.finite_of_finrank_pos
  have h := mult_ne_zero (w := w)
  rw [← mult_mul_finrank v w, mul_ne_zero_iff] at h
  exact Nat.pos_of_ne_zero h.2

/-- Lying over is transitive for infinite places in a field tower. -/
theorem LiesOver.trans {k L : Type*} [Field k] [Field L]
    [Algebra k K] [Algebra K L] [Algebra k L] [IsScalarTower k K L]
    (u : InfinitePlace L) (w : InfinitePlace K) (v : InfinitePlace k)
    [u.LiesOver w] [w.LiesOver v] : u.LiesOver v := by
  have h : u.comap (algebraMap k L) = v := by
    rw [IsScalarTower.algebraMap_eq k K L, InfinitePlace.comap_comp,
      InfinitePlace.LiesOver.comap_eq u w, InfinitePlace.LiesOver.comap_eq w v]
  exact ⟨congrArg Subtype.val h⟩

/-- Canonical maps between archimedean completions compose in a tower of fields. -/
@[simp]
theorem _root_.NumberField.LiesOver.completionMap_comp
    {M : Type*} [Field M] [Algebra L M] [Algebra K M] [IsScalarTower K L M]
    {v : InfinitePlace K} {w : InfinitePlace L} {u : InfinitePlace M}
    [w.LiesOver v] [u.LiesOver w] :
    (LiesOver.completionMap (v := w) (w := u)).comp
        (LiesOver.completionMap (v := v) (w := w)) =
      @LiesOver.completionMap K M _ _ _ v u (InfinitePlace.LiesOver.trans u w v) := by
  let _ : u.LiesOver v := InfinitePlace.LiesOver.trans u w v
  apply DFunLike.coe_injective
  apply (InfinitePlace.Completion.denseRange_coe v).equalizer
    ((LiesOver.continuous_completionMap (v := w) (w := u)).comp (LiesOver.continuous_completionMap (v := v) (w := w)))
    (LiesOver.continuous_completionMap (v := v) (w := u))
  funext x
  simp [Function.comp_apply, LiesOver.completionMap_coe,
    WithAbs.algebraMap_left_apply, WithAbs.algebraMap_right_apply,
    ← IsScalarTower.algebraMap_apply]

end NumberField.InfinitePlace

namespace NumberField.InfinitePlace

variable {K L M : Type*} [Field K] [Field L] [Field M] [Algebra K L] [Algebra L M]
  [Algebra K M] [IsScalarTower K L M]

/-- Infinite places over `v` correspond to pairs of successive infinite places through an
intermediate field. -/
def liesOverTowerEquiv (v : InfinitePlace K) :
    (Σ w : {w : InfinitePlace L // w.LiesOver v},
      {u : InfinitePlace M // u.LiesOver w.1}) ≃
      {u : InfinitePlace M // u.LiesOver v} where
  toFun p := by
    let _ : p.2.1.LiesOver p.1.1 := p.2.2
    let _ : p.1.1.LiesOver v := p.1.2
    exact ⟨p.2.1, LiesOver.trans p.2.1 p.1.1 v⟩
  invFun u := by
    let _ : u.1.LiesOver v := u.2
    let w := u.1.comap (algebraMap L M)
    have hw : w.LiesOver v := by
      have h : w.comap (algebraMap K L) = v := by
        rw [← comap_comp, ← IsScalarTower.algebraMap_eq K L M,
          LiesOver.comap_eq u.1 v]
      exact ⟨congrArg Subtype.val h⟩
    exact ⟨⟨w, hw⟩, ⟨u.1, InfinitePlace.liesOver_comap u.1⟩⟩
  left_inv p := by
    rcases p with ⟨⟨w, hw⟩, ⟨u, hu⟩⟩
    let _ : u.LiesOver w := hu
    have h : u.comap (algebraMap L M) = w := LiesOver.comap_eq u w
    subst w
    rfl
  right_inv u := Subtype.ext (by rfl)

@[simp]
theorem liesOverTowerEquiv_apply (v : InfinitePlace K)
    (p : Σ w : {w : InfinitePlace L // w.LiesOver v},
      {u : InfinitePlace M // u.LiesOver w.1}) :
    (liesOverTowerEquiv (L := L) (M := M) v p).1 = p.2.1 :=
  by simp [liesOverTowerEquiv]

end NumberField.InfinitePlace
