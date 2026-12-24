/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Ported from https://github.com/TauCetiProject/TauCeti, commit 60d20a3f9e61779462285003ca03dae654693043,
file `TauCeti/NumberTheory/LocalField/UnitFiltration/Lattice.lean`.
-/
import TauCeti.NumberTheory.LocalField.UnitFiltration.Lattice

/-!
# Completeness of the unit filtration of a lattice

The one declaration of the current Tau Ceti `UnitFiltration/Lattice.lean` that the pinned
version lacks: the infinite product of elements `y n ∈ 1 + ϖ ^ n • A` converges in step zero
(`TauCeti.IsUnitFiltrationLattice.exists_forall_div_prod_mem_filtration`).
-/

noncomputable section

open ValuativeRel IsLocalRing Submodule MulAction
open scoped Pointwise

namespace TauCeti

variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]

namespace IsUnitFiltrationLattice

variable {ϖ : 𝒪[K]} {A : Submodule 𝒪[K] 𝒪[L]} (hA : IsUnitFiltrationLattice ϖ A)

/-- **The unit filtration of a lattice is complete.** If `y n` lies in the `n`-th step
`1 + ϖ ^ n • A` for every `n`, the infinite product `∏ n, y n` converges to some `s` in step zero,
in the sense that `s` differs from the `n`-th partial product by an element of the `n`-th step. -/
theorem exists_forall_div_prod_mem_filtration (y : ℕ → Lˣ) (hy : ∀ n, y n ∈ hA.filtration n) :
    ∃ s ∈ hA.filtration 0, ∀ n, s / ∏ i ∈ Finset.range n, y i ∈ hA.filtration n := by
  -- The candidates `C n` for the `n`-th partial product `P n` form a decreasing chain of nonempty
  -- closed subsets of the compact group `U(L, 1)`, so their intersection is nonempty.
  set P : ℕ → Lˣ := fun n ↦ ∏ i ∈ Finset.range n, y i
  set C : ℕ → Set Lˣ := fun n ↦ (fun s ↦ s / P n) ⁻¹' (hA.filtration n : Set Lˣ)
  have hclosed (n : ℕ) : IsClosed (C n) :=
    ((hA.filtration n).isClosed_of_isOpen (hA.isOpen_filtration n)).preimage
      (continuous_id.div_const _)
  have hC0 : C 0 = hA.filtration 0 := by ext s; simp [C, P]
  have hcompact : IsCompact (C 0) := by
    rw [hC0]
    exact (isCompact_unitFiltration 1).of_isClosed_subset (hC0 ▸ hclosed 0)
      (hA.filtration_le_unitFiltration_succ 0)
  have hdecr (n : ℕ) : C (n + 1) ⊆ C n := fun s hs ↦ by
    have h : s / P n = s / P (n + 1) * y n := by
      simp only [P, Finset.prod_range_succ, div_mul_eq_div_div, div_mul_cancel]
    simp only [C, Set.mem_preimage, SetLike.mem_coe] at hs ⊢
    rw [h]
    exact mul_mem (hA.filtration_antitone n.le_succ hs) (hy n)
  obtain ⟨s, hs⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C hdecr
    (fun n ↦ ⟨P n, by simp [C]⟩) hcompact hclosed
  rw [Set.mem_iInter] at hs
  exact ⟨s, by simpa [hC0] using hs 0, hs⟩

end IsUnitFiltrationLattice

end TauCeti
