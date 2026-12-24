import SectionConjecture.PartI.RetainedComparison
import SectionConjecture.PartI.SplitTate
import SectionConjecture.Standard.JacobianGenus

/-!
# Translations for the product of differences

In draft §5, `splitglobal.tex` l.427–432, one translation for each subgroup suffices at all
levels. Include the whole Tate module to account for the trivial character as well.
-/

namespace SectionConjecture.DeckComparison

open TauCeti Foundations.HochschildSerre
open scoped Semidirect

variable {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero K] [CharZero F]
  {f : GK K F → Pi1 K F} {p : ℕ} [Fact p.Prime] {𝒞 : CoverTower f p}
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ρ : G →* ContinuousOut (GeomProP K F p)} {s : AbelianSplitting ρ} {χ : G →* ℤ_[p]ˣ}
  [∀ n : ℕ, Finite (Gamma ρ ⧸ gammaLevel ρ (p ^ n))] {hρ : Continuous ρ} {hχ : Continuous χ}
  {hq : ∀ n : ℕ, IsOpen (gammaLevel ρ (p ^ n) : Set (Gamma ρ))}
  {r : Pi1 K F →* OuterPullback ρ} {ιK : Kbar K F ≃ₐ[K] AlgebraicClosure K}

/-- The translations of draft §5, equation `eq:diffprod`, simultaneously meet every retained
subgroup at each level. Their powers of exponent `p ^ m` approach the identity without reaching
it. -/
theorem exists_translations_mem_levelSet (𝒟 : DeckComparison 𝒞 s χ hρ hχ hq r ιK)
    (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F)
    (hD : IsTopologicallyFinitelyGenerated (GeomProP K F p)) {ℋ : Set (Submodule ℤ_[p] 𝒞.T)}
    (hℋ : ℋ.Finite) (hℋ₀ : ∀ H ∈ ℋ, H ≠ ⊥) :
    ∃ as : List (TopologicalAbelianization (GeomProP K F p)),
      (∀ n, ∀ S ∈ 𝒟.levelSet ℋ n, ∃ a ∈ as, (a : TLevel (GeomProP K F p) (p ^ n)) ∈ S) ∧
      ∀ a ∈ as, (∀ m : ℕ, (SemidirectProduct.inl a : Gamma ρ) ^ p ^ m ≠ 1) ∧
        ∀ U : OpenNormalSubgroup (Gamma ρ), ∃ m : ℕ,
          (SemidirectProduct.inl a : Gamma ρ) ^ p ^ m ∈ U := by
  classical
  -- Pulling open subgroups back to the abelianization avoids a finite generation argument.
  clear hD
  have hrank : Module.finrank ℤ_[p] 𝒞.T = 2 * genus K F :=
    (SplitLocal.finrank_tate 𝒞.𝒥X (AlgebraicClosure K) p).trans
      (congrArg (2 * ·) (JacobianGenus.dimNat_eq_genus hF 𝒞.X 𝒞.ηX
        ⟨𝒞.flat_ηX, 𝒞.mono_ηX⟩ 𝒞.𝒥X))
  have : Nontrivial 𝒞.T := Module.nontrivial_of_finrank_pos (R := ℤ_[p]) (by omega)
  have : Module.Free ℤ_[p] 𝒞.T := SplitLocal.free_tate 𝒞.𝒥X (AlgebraicClosure K) p
  let I := ↥(insert ⊤ ℋ)
  let : Fintype I := (hℋ.insert ⊤).fintype
  have hne (H : I) : H.val ≠ ⊥ := by
    rcases H.property with h | h
    · rw [h]
      exact top_ne_bot
    · exact hℋ₀ _ h
  choose x hx hx₀ using fun H : I => Submodule.exists_mem_ne_zero_of_ne_bot (hne H)
  let a (H : I) := (𝒟.θT.symm (x H)).toMul
  have ha (H : I) : 𝒟.θT (Additive.ofMul (a H)) = x H := 𝒟.θT.apply_symm_apply _
  refine ⟨Finset.univ.toList.map a, ?_, ?_⟩
  · intro n S hS
    obtain ⟨H, hH, he⟩ := hS
    let i : I := ⟨H, hH⟩
    refine ⟨a i, List.mem_map.mpr ⟨i, by simp, rfl⟩, ?_⟩
    have hmem : 𝒟.θ n (a i : TLevel (GeomProP K F p) (p ^ n)) ∈ S.map (𝒟.θ n).toMonoidHom := by
      rw [← he, 𝒟.θ_mk, ha]
      exact AddSubgroup.mem_map_of_mem _ (hx i)
    obtain ⟨t, ht, heq⟩ := hmem
    exact (𝒟.θ n).injective heq ▸ ht
  · intro b hb
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hb
    constructor
    · intro m hm
      rw [← map_pow, ← map_one (SemidirectProduct.inl : _ →* Gamma ρ)] at hm
      have h : (p ^ m : ℕ) • Additive.ofMul (a i) = 0 :=
        congrArg Additive.ofMul (SemidirectProduct.inl_injective hm)
      apply_fun 𝒟.θT at h
      rw [map_nsmul, ha, map_zero, ← Nat.cast_smul_eq_nsmul ℤ_[p]] at h
      exact smul_ne_zero (by exact_mod_cast pow_ne_zero m (Fact.out : p.Prime).ne_zero)
        (hx₀ i) h
    · intro U
      let V := U.comap SemidirectProduct.inl SemidirectTop.continuous_inl
      have hV := isProP_iff.mp (isProP_geomProP K F p).topologicalAbelianization_self V
      obtain ⟨m, hm⟩ := hV (a i)
      refine ⟨m, ?_⟩
      rw [← map_pow]
      exact (QuotientGroup.eq_one_iff (N := V.toSubgroup) _).mp
        (by rwa [QuotientGroup.mk_pow])

end SectionConjecture.DeckComparison
