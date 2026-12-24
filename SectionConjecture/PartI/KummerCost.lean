import SectionConjecture.Standard.KummerFunctoriality
import SectionConjecture.Standard.KummerSaturated
import SectionConjecture.Standard.LocalFieldFinite
import SectionConjecture.PartI.DefectProperties
import Mathlib.Algebra.Module.Torsion.Prod

/-!
# Lemma 5.3: the Kummer cost of the new classes, general form

Draft §5, Lemma 5.3 (`lem:kcost`, `splitglobal.tex` l.471–498). Let `M` be a finite `ℤ_p`-module
with a submodule `M^new`, and `Φ : M → H¹(Gal(K̄/K), T_pJ)` a linear map with values unramified
outside a finite set `S`. Suppose that `J` and an abelian variety `F` are related by
`a : J → F` and `i : F → J` with `i_* a_* Φ(x) = N Φ(x)` for `x ∈ M^new` and some `N ≠ 0`. For an
embedding `σ : K → ℂ_p`, let `N_σ = {x ∈ M^new : loc_σ Φ(x) ∈ κ(J(K_σ))}` (`kummerLocus`). Then:
* `isTorsionFree_quotient_kummerLocus`, `isTorsionFree_quotient_kummerLocus_localField`: if
  `M^new` is saturated in `M`, so is `N_σ`;
* `finrank_le_finrank_kummerLocus_add_defect`: `rank M^new ≤ rank N_σ + δ_p(F/K)`.

Proof. Saturation: `M / N_σ` embeds in `M / M^new × H¹(K_σ, T_pJ) / κ(J(K_σ))`, and the second
factor is torsion-free (`isTorsionFree_quotient_kummerImage`, #911). Rank: consider
`ψ : M^new → H¹(K_σ, T_pF) / κ(F(K_σ))`, `x ↦ loc_σ (a_* Φ x)`. Its image lies in the
`σ`-component of the image of the classes of `F` unramified outside `S` under `kummerCost`, which
has rank at most `δ_p(F/K)` (`rank_kummerCost_le`). Its kernel lies in `N_σ`: if
`loc_σ (a_* Φ x) ∈ κ(F(K_σ))`, then `N loc_σ Φ(x) = i_* loc_σ (a_* Φ x) ∈ κ(J(K_σ))`, by
functoriality of Kummer images and localization, so `loc_σ Φ(x) ∈ κ(J(K_σ))` by saturation.
Rank–nullity over `ℤ_p` gives the bound. ("Thus we can estimate codimension rationally… The
assertion follows by projecting to `v` and using the preceding coefficient calculation and
functoriality of Kummer under the inclusion up to isogeny in `J_n`", l.480–498.)
-/

open TauCeti SAV CategoryTheory TauCeti.AlgebraicGeometry Module
open TauCeti.ContinuousCohomology (coeffMap)

namespace SectionConjecture.PartI

open Standard Standard.KummerNaturality

noncomputable section

variable {K : Type} [Field K] [CharZero K] {p : ℕ} [Fact p.Prime]
  {Kb : Type} [Field Kb] [Algebra K Kb] [IsAlgClosure K Kb] {J : AbelianVariety K}
  {M : Type} [AddCommGroup M] [Module ℤ_[p] M] {L : Type} [Field L] [Algebra K L]
  (Mnew : Submodule ℤ_[p] M)
  (Φ : M →ₗ[ℤ_[p]] continuousCohomology 1 (globalTateRep (ofTC J) Kb p))

/-- **The locally Kummer part of `M^new`** (draft §5, `lem:kcost`, l.471–475): the `x ∈ M^new`
whose class `Φ(x)` localizes, along `ισ : K̄ → L̄`, into the integral Kummer image of `J(L)`. -/
def kummerLocus (ισ : Kb →ₐ[K] AlgebraicClosure L) : Submodule ℤ_[p] M :=
  Mnew ⊓ (kummerImage (ofTC J) L p).comap
    ((ConcreteCategory.hom (locTate ισ 1)).toLinearMap ∘ₗ Φ)

variable {Mnew Φ} in
theorem mem_kummerLocus {ισ : Kb →ₐ[K] AlgebraicClosure L} {x : M} :
    x ∈ kummerLocus Mnew Φ ισ ↔ x ∈ Mnew ∧ locTate ισ 1 (Φ x) ∈ kummerImage (ofTC J) L p :=
  Iff.rfl

/-- **Saturation of the locally Kummer part**: if `M^new` is saturated in `M` and the integral
Kummer image is saturated, then `kummerLocus` is saturated in `M`. -/
theorem isTorsionFree_quotient_kummerLocus (ισ : Kb →ₐ[K] AlgebraicClosure L)
    [Module.IsTorsionFree ℤ_[p] (M ⧸ Mnew)]
    [Module.IsTorsionFree ℤ_[p]
      (continuousCohomology 1 (tateRep (ofTC J) L p) ⧸ kummerImage (ofTC J) L p)] :
    Module.IsTorsionFree ℤ_[p] (M ⧸ kummerLocus Mnew Φ ισ) := by
  let g := (ConcreteCategory.hom (locTate ισ 1)).toLinearMap ∘ₗ Φ
  let φ := Mnew.mkQ.prod ((kummerImage (ofTC J) L p).mkQ ∘ₗ g)
  have hker : LinearMap.ker φ = kummerLocus Mnew Φ ισ := by
    rw [LinearMap.ker_prod, Submodule.ker_mkQ, LinearMap.ker_comp, Submodule.ker_mkQ]
    rfl
  let F := (kummerLocus Mnew Φ ισ).liftQ φ hker.ge
  have hF : Function.Injective F :=
    LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ _ _ hker.le)
  exact hF.moduleIsTorsionFree F (map_smul F)

variable [NumberField K]

/-- **Saturation of the locally Kummer part at a place over `p`**: if `M^new` is saturated in
`M`, so is `kummerLocus` along `ι : K̄ → \overline{K_σ}`, since the integral Kummer image over the
finite extension `K_σ` of `ℚ_p` is saturated (`isTorsionFree_quotient_kummerImage`). -/
theorem isTorsionFree_quotient_kummerLocus_localField (σ : K →+* ℂ_[p])
    (ισ : Kb →ₐ[K] AlgebraicClosure (localField p σ)) [Module.IsTorsionFree ℤ_[p] (M ⧸ Mnew)] :
    Module.IsTorsionFree ℤ_[p] (M ⧸ kummerLocus Mnew Φ ισ) :=
  have := isTorsionFree_quotient_kummerImage (ofTC J) (localField p σ) p
  isTorsionFree_quotient_kummerLocus Mnew Φ ισ

/-- **Lemma 5.3, general form, the rank bound** (draft §5, `lem:kcost`, l.471–498): under
`i_* a_* Φ = N Φ` on `M^new` with `N ≠ 0` and `Φ` unramified outside `S`, the locally Kummer part
of `M^new` at `σ` has corank at most `δ_p(F/K)` in `M^new`. -/
theorem finrank_le_finrank_kummerLocus_add_toNat_defect [Module.Finite ℤ_[p] M] (S : Finset ℕ)
    (ι : ∀ σ : K →+* ℂ_[p], Kb →ₐ[K] AlgebraicClosure (localField p σ))
    {F : AbelianVariety K} (a : J ⟶ F) (i : F ⟶ J)
    (hΦ : ∀ x, Φ x ∈ unramifiedOutside p (ofTC J) Kb S) {N : ℤ_[p]} (hN : N ≠ 0)
    (hai : ∀ x ∈ Mnew, coeffMap (globalTateRepHom Kb p i) 1
      (coeffMap (globalTateRepHom Kb p a) 1 (Φ x)) = N • Φ x)
    (σ : K →+* ℂ_[p]) (O : AV.OriginChart (ofTC F)) (u : ∀ σ, O.Logarithm (EmbCp p σ)) :
    finrank ℤ_[p] Mnew ≤
      finrank ℤ_[p] (kummerLocus Mnew Φ (ι σ)) + (defect p (ofTC F) O u).toNat := by
  let aS := (ConcreteCategory.hom (coeffMap (globalTateRepHom Kb p a) 1)).toLinearMap
  let kc := kummerCost p (ofTC F) Kb ι
  let ψ := (LinearMap.proj σ) ∘ₗ kc ∘ₗ aS ∘ₗ Φ
  let ψ' := ψ.domRestrict Mnew
  -- The kernel of `ψ'` lies in the locally Kummer part.
  have hker (x : Mnew) (hx : ψ' x = 0) : (x : M) ∈ kummerLocus Mnew Φ (ι σ) := by
    refine ⟨x.2, ?_⟩
    have h1 : locTate (ι σ) 1 (aS (Φ x)) ∈ kummerImage (ofTC F) (localField p σ) p :=
      (Submodule.Quotient.mk_eq_zero _).1 hx
    have h2 := kummerImage_map_le p (localField p σ) i (Submodule.mem_map_of_mem h1)
    have h3 : coeffMap (tateRepHom (localField p σ) p i) 1 (locTate (ι σ) 1 (aS (Φ x))) =
        N • locTate (ι σ) 1 (Φ x) := by
      rw [← locTate_coeffMap (ι σ) i]
      exact (congrArg (locTate (ι σ) 1) (hai x x.2)).trans (map_smul _ _ _)
    change coeffMap (tateRepHom (localField p σ) p i) 1 (locTate (ι σ) 1 (aS (Φ x))) ∈ _ at h2
    rw [h3] at h2
    have := isTorsionFree_quotient_kummerImage (ofTC J) (localField p σ) p
    have h4 : N • (Submodule.Quotient.mk (locTate (ι σ) 1 (Φ x)) :
        _ ⧸ kummerImage (ofTC J) (localField p σ) p) = 0 := by
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      exact h2
    exact (Submodule.Quotient.mk_eq_zero (kummerImage (ofTC J) (localField p σ) p)).1
      ((smul_eq_zero_iff_right hN).1 h4)
  -- The image of `ψ'` has rank at most the defect of `F`.
  have hrange : Module.rank ℤ_[p] (LinearMap.range ψ') ≤ (defect p (ofTC F) O u).toNat := by
    rw [LinearMap.range_domRestrict]
    refine le_trans ?_ (rank_kummerCost_le p (ofTC F) Kb S ι O u)
    have hle : Mnew.map (aS ∘ₗ Φ) ≤ unramifiedOutside p (ofTC F) Kb S := by
      rintro _ ⟨x, -, rfl⟩
      exact unramifiedOutside_map_le Kb p S a (Submodule.mem_map_of_mem (hΦ x))
    rw [Submodule.map_comp (kc ∘ₗ aS ∘ₗ Φ) (LinearMap.proj σ), Submodule.map_comp (aS ∘ₗ Φ) kc]
    exact (rank_map_le _ _).trans (Submodule.rank_mono (Submodule.map_mono hle))
  -- The kernel of `ψ'` has rank at most that of the locally Kummer part.
  have hkerle : Module.rank ℤ_[p] (LinearMap.ker ψ') ≤
      Module.rank ℤ_[p] (kummerLocus Mnew Φ (ι σ)) :=
    LinearMap.rank_le_of_injective (((Mnew.subtype ∘ₗ (LinearMap.ker ψ').subtype)).codRestrict
      (kummerLocus Mnew Φ (ι σ)) fun x ↦ hker x.1 x.2)
      fun x y hxy ↦ Subtype.ext (Subtype.ext
        (congrArg (fun z : kummerLocus Mnew Φ (ι σ) ↦ (z : M)) hxy))
  have h : (finrank ℤ_[p] Mnew : Cardinal) ≤
      ((finrank ℤ_[p] (kummerLocus Mnew Φ (ι σ)) + (defect p (ofTC F) O u).toNat : ℕ) :
        Cardinal) := by
    rw [Nat.cast_add, Module.finrank_eq_rank, Module.finrank_eq_rank,
      ← LinearMap.rank_range_add_rank_ker ψ', add_comm]
    exact add_le_add hkerle hrange
  exact_mod_cast h

/-- **Lemma 5.3, general form, the rank bound in `ℤ`**: `rank M^new ≤ rank N_σ + δ_p(F/K)`. -/
theorem finrank_le_finrank_kummerLocus_add_defect [Module.Finite ℤ_[p] M] (S : Finset ℕ)
    (ι : ∀ σ : K →+* ℂ_[p], Kb →ₐ[K] AlgebraicClosure (localField p σ))
    {F : AbelianVariety K} (a : J ⟶ F) (i : F ⟶ J)
    (hΦ : ∀ x, Φ x ∈ unramifiedOutside p (ofTC J) Kb S) {N : ℤ_[p]} (hN : N ≠ 0)
    (hai : ∀ x ∈ Mnew, coeffMap (globalTateRepHom Kb p i) 1
      (coeffMap (globalTateRepHom Kb p a) 1 (Φ x)) = N • Φ x)
    (σ : K →+* ℂ_[p]) (O : AV.OriginChart (ofTC F)) (u : ∀ σ, O.Logarithm (EmbCp p σ)) :
    (finrank ℤ_[p] Mnew : ℤ) ≤
      finrank ℤ_[p] (kummerLocus Mnew Φ (ι σ)) + defect p (ofTC F) O u := by
  have h := finrank_le_finrank_kummerLocus_add_toNat_defect Mnew Φ S ι a i hΦ hN hai σ O u
  have h0 := defect_nonneg p (ofTC F) O u
  omega

end

end SectionConjecture.PartI
