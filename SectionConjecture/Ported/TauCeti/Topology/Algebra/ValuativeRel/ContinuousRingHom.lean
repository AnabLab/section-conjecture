/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import Mathlib.Topology.Algebra.ValuativeRel.ValuativeTopology
public import TauCeti.RingTheory.Valuation.ValuativeRel.Extension
public import Mathlib.Topology.Algebra.TopologicallyNilpotent
import Mathlib.GroupTheory.ArchimedeanDensely

/-!
# Continuity and compatibility of valued field homomorphisms

Ported from the TauCetiProject/TauCeti repository at
`e4721ea70b3301070d39323ed3a4791b423c9e3b`, file
`TauCeti/Topology/Algebra/ValuativeRel/ContinuousRingHom.lean`.

Includes the two valuative topology lemmas from
`TauCeti/RingTheory/Valuation/Continuous/TopologicallyNilpotent.lean` at the same revision.
The first proof uses the power entering a neighbourhood directly.
This excerpt keeps the two ring homomorphism lemmas used to transport
the cyclotomic character of a local Artin symbol. The pin already has a version of
`TauCeti.continuous_algebraMap_of_valuativeExtension` in `LocalField.FiniteExtension.Basic`.
-/

public section

section ValuativeTopology

open Filter ValuativeRel

variable {R : Type*} [Ring R] [ValuativeRel R] [TopologicalSpace R] [IsValuativeTopology R]

/-- **A topologically nilpotent element has valuation `< 1`** in a valuative topology, since the
open unit ball is a neighbourhood of `0`. -/
theorem IsTopologicallyNilpotent.valuation_lt_one {x : R} (hx : IsTopologicallyNilpotent x) :
    valuation R x < 1 := by
  have hmem : {x : R | valuation R x < 1} ∈ nhds 0 :=
    (IsValuativeTopology.mem_nhds_zero_iff _).mpr ⟨1, fun _ hz ↦ hz⟩
  obtain ⟨n, hn⟩ := hx.exists_pow_mem_of_mem_nhds hmem
  change valuation R (x ^ n) < 1 at hn
  rw [map_pow] at hn
  exact not_le.mp fun h ↦ hn.not_ge (one_le_pow₀ h)

namespace TauCeti

/-- **An element of valuation `< 1` is topologically nilpotent** when the value group is
archimedean: its powers enter every ball `{z | v z < γ}` around `0`. -/
theorem isTopologicallyNilpotent_of_valuation_lt_one [MulArchimedean (ValueGroupWithZero R)]
    {x : R} (hx : valuation R x < 1) : IsTopologicallyNilpotent x := by
  refine (IsValuativeTopology.hasBasis_nhds_zero R).tendsto_right_iff.mpr fun γ _ ↦ ?_
  obtain ⟨n, hn⟩ := exists_pow_lt₀ hx γ
  filter_upwards [eventually_ge_atTop n] with m hm
  rw [map_pow]
  exact (pow_le_pow_right_of_le_one' hx.le hm).trans_lt hn

end TauCeti
end ValuativeTopology

open ValuativeRel

section RingHom

variable {K L : Type*} [DivisionRing K] [ValuativeRel K] [TopologicalSpace K]
  [IsValuativeTopology K] [IsNontrivial K] [MulArchimedean (ValueGroupWithZero K)]
  [DivisionRing L] [ValuativeRel L] [TopologicalSpace L] [IsValuativeTopology L]
  [MulArchimedean (ValueGroupWithZero L)]

namespace RingHom

/-- **A continuous ring homomorphism preserves the valuation up to equivalence**: the pullback of
the valuation of `L` along a continuous `f : K →+* L` is equivalent to the valuation of `K`. -/
theorem isEquiv_comap_valuation_of_continuous (f : K →+* L) (hf : Continuous f) :
    ((valuation L).comap f).IsEquiv (valuation K) := by
  refine Valuation.isEquiv_iff_val_lt_one.mpr fun {x} ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  swap
  · -- Continuity carries topological nilpotence from `x` to `f x`.
    exact ((TauCeti.isTopologicallyNilpotent_of_valuation_lt_one hx).map hf).valuation_lt_one
  -- Otherwise `1 ≤ v_K x`. With `0 < v_K a < 1`, `v_K (a / xⁿ) < 1`, hence
  -- `v_L (f a) < v_L (f x) ^ n` for every `n`, contradicting `v_L (f x) < 1` as the value group
  -- of `L` is archimedean.
  rw [Valuation.comap_apply] at hx
  by_contra hx1
  rw [not_lt] at hx1
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx1
  obtain ⟨γ, hγ0, hπ⟩ := IsNontrivial.exists_lt_one (R := K)
  obtain ⟨a, rfl⟩ := valuation_surjective γ
  have ha : a ≠ 0 := by rintro rfl; simp at hγ0
  have hfa : valuation L (f a) ≠ 0 := by simpa using f.injective.ne ha
  obtain ⟨n, hn⟩ := exists_pow_lt₀ hx (Units.mk0 _ hfa)
  have hlt : valuation K (a / x ^ n) < 1 := by
    rw [map_div₀, map_pow, div_lt_one₀ (pow_pos (zero_lt_iff.mpr (by simpa using hx0)) n)]
    exact hπ.trans_le (one_le_pow₀ hx1)
  have hlt' := ((TauCeti.isTopologicallyNilpotent_of_valuation_lt_one hlt).map hf).valuation_lt_one
  rw [map_div₀, map_pow, map_div₀, map_pow,
    div_lt_one₀ (pow_pos (zero_lt_iff.mpr (by simpa using f.injective.ne hx0)) n)] at hlt'
  exact hn.not_gt hlt'

/-- **A continuous ring homomorphism preserves and reflects the valuative relation.** -/
@[simp]
theorem map_vle_map_iff_of_continuous (f : K →+* L) (hf : Continuous f) (x y : K) :
    f x ≤ᵥ f y ↔ x ≤ᵥ y := by
  rw [(valuation L).vle_iff_le, (valuation K).vle_iff_le]
  exact f.isEquiv_comap_valuation_of_continuous hf x y

end RingHom

end RingHom
