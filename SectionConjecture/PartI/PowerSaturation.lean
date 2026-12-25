import Mathlib.Algebra.Module.Submodule.Pointwise
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.Dimension.Torsion.Finite

/-!
# Saturation at a scalar

The division step in draft Theorem 5.1 (`thm:metrotower`, splitglobal.tex lines 569–581).
Saturation at `p` implements the intersection of the rational span with the integral lattice.
-/

namespace SectionConjecture.PartI

open scoped Pointwise

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The submodule of elements that lie in `A` after multiplication by a power of `a`. -/
def powerSaturation (a : R) (A : Submodule R M) : Submodule R M :=
  (Submodule.torsion' R (M ⧸ A) (Submonoid.powers a)).comap A.mkQ

/-- Membership in the saturation is equivalent to clearing a power of the chosen scalar. -/
theorem mem_powerSaturation_iff {a : R} {A : Submodule R M} {x : M} :
    x ∈ powerSaturation a A ↔ ∃ n : ℕ, a ^ n • x ∈ A := by
  rw [powerSaturation, Submodule.mem_comap, Submodule.mem_torsion'_iff]
  constructor
  · rintro ⟨⟨b, hb⟩, hx⟩
    obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp hb
    exact ⟨n, (Submodule.Quotient.mk_eq_zero A).mp ((map_smul A.mkQ (a ^ n) x).trans hx)⟩
  · rintro ⟨n, hx⟩
    refine ⟨⟨a ^ n, ⟨n, rfl⟩⟩, ?_⟩
    change a ^ n • A.mkQ x = 0
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hx

/-- A submodule is contained in its saturation at any scalar. -/
theorem le_powerSaturation (a : R) (A : Submodule R M) : A ≤ powerSaturation a A :=
  fun _ hx ↦ mem_powerSaturation_iff.mpr ⟨0, by simpa using hx⟩

/-- Saturation at a nonzero scalar preserves rank over a domain. The quotient of the
saturation by the original submodule is torsion. -/
theorem powerSaturation_rank [IsDomain R] {a : R} (ha : a ≠ 0) (A : Submodule R M) :
    Module.rank R (powerSaturation a A) = Module.rank R A := by
  let B := powerSaturation a A
  let N := A.comap B.subtype
  have hN : Module.IsTorsion R (B ⧸ N) := by
    intro z
    obtain ⟨y, rfl⟩ := N.mkQ_surjective z
    obtain ⟨n, hn⟩ := mem_powerSaturation_iff.mp y.prop
    refine ⟨⟨a ^ n, mem_nonZeroDivisors_iff_ne_zero.mpr (pow_ne_zero _ ha)⟩, ?_⟩
    change a ^ n • N.mkQ y = 0
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hn
  let e : N ≃ₗ[R] A := Submodule.comap_equiv_self_of_inj_of_le B.subtype_injective
    (by simpa using le_powerSaturation a A)
  have he := HasRankNullity.rank_quotient_add_rank N
  rw [hN.rank_eq_zero, zero_add, e.rank_eq] at he
  exact he.symm

/-- The finite rank is unchanged by saturation at a nonzero scalar. This gives the
rank bound on the enlarged lattice in the proof of draft Theorem 5.1. -/
theorem powerSaturation_finrank [IsDomain R] {a : R} (ha : a ≠ 0) (A : Submodule R M) :
    Module.finrank R (powerSaturation a A) = Module.finrank R A :=
  congrArg Cardinal.toNat (powerSaturation_rank ha A)

/-- Dividing the containment in the proof of draft Theorem 5.1 amounts to subtracting
a multiple of the scalar and then using the original relation to witness saturation. -/
theorem mem_powerSaturation_add_of_smul_mem (a : R) (A : Submodule R M) {s : ℕ} {x : M}
    (h : a ^ s • x ∈ A ⊔ a ^ (s + 1) • (⊤ : Submodule R M)) :
    x ∈ powerSaturation a A ⊔ a • (⊤ : Submodule R M) := by
  obtain ⟨y, hy, z, hz, hxyz⟩ := Submodule.mem_sup.mp h
  obtain ⟨w, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hz
  have hmem : x - a • w ∈ powerSaturation a A := by
    refine mem_powerSaturation_iff.mpr ⟨s, ?_⟩
    rwa [smul_sub, ← mul_smul, ← pow_succ, ← hxyz, add_sub_cancel_right]
  exact Submodule.mem_sup.mpr ⟨x - a • w, hmem, a • w,
    Submodule.smul_mem_pointwise_smul w a ⊤ Submodule.mem_top, sub_add_cancel _ _⟩

end SectionConjecture.PartI
