import SectionConjecture.PartI.RowCoverPullback

/-!
# Detecting an extended row on the multiplicative Tate module

The selected row modulo `p` is nonzero on the multiplicative part itself
(`splitlocal.tex`, lines 42–62 and 98–104). We separate the statement about quotients
from the identification of the multiplicative part with the annihilator of `L`.
-/

open scoped Pointwise

namespace SectionConjecture.SplitPieces
open LocalCover SplitLocal SplitIsog SmoothProjCurve

/-- An extension to `T` of a row selected by `M + pL` takes a unit value on `M`.
For the application to the special Kummer class, `M` is the multiplicative Tate module. -/
theorem exists_isUnit_of_isSelected {K : Type} [Field K] {X : SmoothProjCurve K}
    {𝒥 : X.AbelJacobiSystem} {z : X.Point K} {O : ValuationSubring K} {𝒢 : GoodModels 𝒥 z O}
    {Ω : Type} [Field Ω] [Algebra K Ω] {V : ValuationSubring Ω}
    {hV : V.comap (algebraMap K Ω) = O} {p : ℕ} [Fact p.Prime] {b n : ℕ}
    {M : Submodule ℤ_[p] (tate 𝒥 Ω p)} (φ : tate 𝒥 Ω p →+ ZMod (p ^ b))
    {χ : Row 𝒢 hV p b n} (hbn : b ≤ n)
    (hφ : ∀ x : connected 𝒥 z 𝒢 hV p,
      χ ⟨(levelSubmodule 𝒥 z 𝒢 hV p b n).mkQ x, Submodule.mem_map_of_mem x.2⟩ = φ x)
    (hsel : RowCharacters.IsSelected
      (wSel 𝒢 hV p b n (M ⊔ (p : ℤ_[p]) • connected 𝒥 z 𝒢 hV p)) χ) :
    1 ≤ b ∧ ∃ t ∈ M, IsUnit (φ t) := by
  obtain ⟨x, hx, hne⟩ := hsel
  have hb : 1 ≤ b := by
    by_contra h
    have : b = 0 := by omega
    subst b
    have : Subsingleton (ZMod (p ^ 0)) := ZMod.subsingleton_iff.mpr (pow_zero p)
    exact hne (Subsingleton.elim _ _)
  obtain ⟨_, hw₀, hwx⟩ := hx
  obtain ⟨w, hw, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hw₀
  obtain ⟨t, ht, u, hu, rfl⟩ := Submodule.mem_sup.mp hw
  obtain ⟨l, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hu
  obtain ⟨y, hy, hyx⟩ := x.2
  have hxy : χ x = φ y := by
    exact (congrArg χ (Subtype.ext hyx.symm)).trans (hφ ⟨y, hy⟩)
  have hm : (p : ℤ_[p]) ^ (b - 1) • (t + (p : ℤ_[p]) • l) - y ∈
      levelSubmodule 𝒥 z 𝒢 hV p b n := by
    rw [← Submodule.Quotient.eq]
    exact hwx.trans hyx.symm
  have hkill (j : ℕ) (hj : b ≤ j) (u : tate 𝒥 Ω p) : φ ((p : ℤ_[p]) ^ j • u) = 0 := by
    rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul, map_nsmul, nsmul_eq_mul,
      (ZMod.natCast_eq_zero_iff _ _).mpr (pow_dvd_pow p hj), zero_mul]
  have heq : φ ((p : ℤ_[p]) ^ (b - 1) • (t + (p : ℤ_[p]) • l)) = φ y := by
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hm
    obtain ⟨u', -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hu
    obtain ⟨v', -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hv
    rw [← sub_eq_zero, ← map_sub, ← huv, map_add, hkill _ le_rfl, hkill _ hbn, add_zero]
  refine ⟨hb, t, ht, RowCharacters.isUnit_of_pow_mul_ne_zero hb ?_⟩
  rw [smul_add, smul_smul, ← pow_succ, Nat.sub_add_cancel hb, map_add, hkill _ le_rfl,
    add_zero, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, map_nsmul, nsmul_eq_mul,
    Nat.cast_pow] at heq
  rwa [heq, ← hxy]

end SectionConjecture.SplitPieces
