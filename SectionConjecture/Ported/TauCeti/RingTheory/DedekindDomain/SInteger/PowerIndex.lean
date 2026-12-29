/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.LinearAlgebra.Dimension.Localization
import SectionConjecture.Ported.TauCeti.GroupTheory.Index.Power
public import SectionConjecture.Ported.TauCeti.RingTheory.DedekindDomain.SInteger.Rank
public import SectionConjecture.Ported.TauCeti.RingTheory.DedekindDomain.SInteger.Power

/-!
# Rank and index of powers in S-units

Ported from the TauCetiProject/TauCeti repository at
`e4721ea70b3301070d39323ed3a4791b423c9e3b`, file
`TauCeti/RingTheory/DedekindDomain/SInteger/Rank.lean`.
This excerpt continues the earlier port from the finite index of the valuation image.
-/

public section

open IsDedekindDomain
open scoped nonZeroDivisors

namespace TauCeti

noncomputable section

variable (R K : Type*) [CommRing R] [IsDedekindDomain R] [Field K]
  [Algebra R K] [IsFractionRing R K]

/-- The S-unit rank is the ordinary unit rank plus the number of allowed primes, provided
the class group is finite and the ordinary units are finitely generated. -/
theorem finrank_sUnits [Finite (ClassGroup R)] [Monoid.FG Rˣ]
    (S : Set (HeightOneSpectrum R)) [Finite S] :
    Module.finrank ℤ (Additive (S.unit K)) =
      Module.finrank ℤ (Additive Rˣ) + Nat.card S := by
  classical
  let := Fintype.ofFinite S
  let f := (Set.unitValuation S K).toAdditive.toIntLinearMap
  let e : Additive (S → Multiplicative ℤ) ≃ₗ[ℤ] (S → ℤ) :=
    (MulEquiv.funMultiplicative S ℤ).symm.toAdditiveLeft.toIntLinearEquiv
  have : Module.Finite ℤ (Additive (S → Multiplicative ℤ)) :=
    Module.Finite.equiv e.symm
  have : Module.IsTorsionFree ℤ (Additive (S → Multiplicative ℤ)) :=
    e.injective.moduleIsTorsionFree _ e.map_smul
  have : (Set.unitValuation S K).range.toAddSubgroup.FiniteIndex :=
    Subgroup.finiteIndex_toAddSubgroup_iff.mpr (finiteIndex_range_unitValuation R K S)
  have hrange : Module.finrank ℤ f.range = Nat.card S := by
    have h := AddSubgroup.finrank_eq_of_finiteIndex
      (Set.unitValuation S K).range.toAddSubgroup
    exact h.trans (e.finrank_eq.trans (by simp [Nat.card_eq_fintype_card]))
  let eker : f.ker ≃+ Additive (Set.unitValuation S K).ker :=
    -- The subgroup wrappers put `Additive` on opposite sides of the subtype. Both maps
    -- preserve the underlying unit and use the defining kernel equation.
    { toFun := fun x => .ofMul ⟨x.val.toMul, x.property⟩
      invFun := fun x => ⟨.ofMul x.toMul.val, x.toMul.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  let ek := (MulEquiv.subgroupCongr (Set.unitValuation_ker S K)).trans
    ((Subgroup.subgroupOfEquivOfLe (Set.unit_mono K S.empty_subset)).trans
      (Set.unitEmptyEquivUnits K))
  have hker : Module.finrank ℤ f.ker = Module.finrank ℤ (Additive Rˣ) :=
    (eker.trans ek.toAdditive).toIntLinearEquiv.finrank_eq
  have : Module.Finite ℤ (Additive (S.unit K)) := Module.Finite.iff_addGroup_fg.mpr
    (AddGroup.fg_iff_mul_fg.mpr inferInstance)
  have h := f.ker.finrank_quotient_add_finrank
  rw [f.quotKerEquivRange.finrank_eq, hrange, hker] at h
  exact h.symm.trans (Nat.add_comm _ _)

/-- **The index of the `n`-th powers of `Kˣ` in the `S`-units**:
`[U_S : U_S ∩ (Kˣ)ⁿ] = n ^ (rank Rˣ + |S|) · #μₙ(K)`, provided the class group is finite and the
ordinary units are finitely generated. The `n`-th powers of `Kˣ` meet the `S`-units in the
`n`-th powers of `S`-units (`Set.range_powMonoidHom_subgroupOf_unit`), whose index in the finitely
generated group `U_S` is counted by its rank (`finrank_sUnits`) and its `n`-torsion, which is
`μₙ(K)` (`Set.natCard_ker_powMonoidHom_unit`). -/
theorem relIndex_range_powMonoidHom_sUnits [Finite (ClassGroup R)] [Monoid.FG Rˣ]
    (S : Set (HeightOneSpectrum R)) [Finite S] (n : ℕ) [NeZero n] :
    (powMonoidHom n : Kˣ →* Kˣ).range.relIndex (S.unit K) =
      n ^ (Module.finrank ℤ (Additive Rˣ) + Nat.card S) * Nat.card (rootsOfUnity n K) := by
  rw [Subgroup.relIndex, Set.range_powMonoidHom_subgroupOf_unit,
    Subgroup.index_range_powMonoidHom_of_fg _ (NeZero.ne n), finrank_sUnits,
    Set.natCard_ker_powMonoidHom_unit]

/-- For a finite set `S` of primes, the `n`-th powers of `Kˣ` cut out of the `S`-units a subgroup
of finite index, provided the class group is finite and the ordinary units are finitely
generated. -/
instance isFiniteRelIndex_range_powMonoidHom_sUnits [Finite (ClassGroup R)] [Monoid.FG Rˣ]
    (S : Set (HeightOneSpectrum R)) [Finite S] (n : ℕ) [NeZero n] :
    (powMonoidHom n : Kˣ →* Kˣ).range.IsFiniteRelIndex (S.unit K) :=
  ⟨by
    rw [relIndex_range_powMonoidHom_sUnits R K S n]
    exact mul_ne_zero (pow_ne_zero _ (NeZero.ne n)) Nat.card_pos.ne'⟩

end

end TauCeti
