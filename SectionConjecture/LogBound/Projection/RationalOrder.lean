import SectionConjecture.LogBound.Kummer.Average
import SectionConjecture.LogBound.Kummer.GaloisAlgebra
import Mathlib.RingTheory.Artinian.Module

/-!
# From integral endomorphisms to their rational span and back

The ambient algebra can be over a larger field, as it is on the
two-adic Tate module. We only invert ordinary positive integers.
-/

open Module

namespace SectionConjecture.LogBound.Kummer

noncomputable section

namespace OrderHull

variable {S B : Type} [Ring S] [Ring B] [Algebra ℚ B]
  (τ : S →+* B)

abbrev hull := Algebra.adjoin ℚ (Set.range τ)

theorem hull_span : (hull τ).toSubmodule = Submodule.span ℚ (Set.range τ) := by
  rw [hull, Algebra.adjoin_eq_span]
  exact congrArg (Submodule.span ℚ) (SetLike.ext'_iff.mp
    (Submonoid.closure_eq τ.range.toSubmonoid))

theorem finite [Module.Finite ℤ S] : Module.Finite ℚ (hull τ) := by
  obtain ⟨n, u, hu⟩ := Module.Finite.exists_fin (R := ℤ) (M := S)
  have he : (hull τ).toSubmodule = Submodule.span ℚ (Set.range (τ ∘ u)) := by
    rw [hull_span]
    refine le_antisymm (Submodule.span_le.mpr ?_)
      (Submodule.span_mono (Set.range_comp_subset_range _ _))
    rintro _ ⟨s, rfl⟩
    have hs : s ∈ Submodule.span ℤ (Set.range u) := by rw [hu]; trivial
    induction hs using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨i, rfl⟩ := h
      exact Submodule.subset_span ⟨i, rfl⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul z _ _ hx =>
      rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℚ]
      exact Submodule.smul_mem _ _ hx
  change Module.Finite ℚ (hull τ).toSubmodule
  rw [he]
  exact Module.Finite.span_of_finite ℚ (Set.finite_range _)

theorem clear {x : B} (hx : x ∈ hull τ) : ∃ n : ℕ, 0 < n ∧ ∃ y, τ y = n • x := by
  change x ∈ (hull τ).toSubmodule at hx
  rw [hull_span] at hx
  induction hx using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨y, rfl⟩ := h
    exact ⟨1, one_pos, y, (one_smul ℕ _).symm⟩
  | zero => exact ⟨1, one_pos, 0, by simp⟩
  | add x y _ _ h g =>
    obtain ⟨n, hn, u, hu⟩ := h
    obtain ⟨m, hm, v, hv⟩ := g
    refine ⟨m * n, Nat.mul_pos hm hn, m • u + n • v, ?_⟩
    rw [map_add, map_nsmul, map_nsmul, hu, hv, smul_add, ← mul_smul, ← mul_smul, mul_comm n]
  | smul r x _ h =>
    obtain ⟨n, hn, u, hu⟩ := h
    refine ⟨n * r.den, Nat.mul_pos hn r.den_pos, r.num • u, ?_⟩
    have hd : r.den • (r • x) = r.num • x := by
      rw [← Nat.cast_smul_eq_nsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ, smul_smul, Rat.den_mul_eq_num]
    rw [map_zsmul, hu, mul_smul, hd, smul_comm n]

end OrderHull
end
end SectionConjecture.LogBound.Kummer
