import SectionConjecture.PartI.LiftsTorsor
import SectionConjecture.PartI.TranslationSeparation

/-!
# The translations fixing the quotient map of a local cover

Let `π : C_N → C_N / H` be a quotient of the local cover by `H ⊆ J[N](Ω)` (a `CoverQuotient`,
splitlocal.tex l.21–33). The translations of `(C_N)_Ω` that fix `π_Ω` are exactly those by `H`,
and `π_Ω`, a base change from `k`, is also fixed by the translations by the conjugates `σ H`,
`σ ∈ Aut(Ω/k)`. So `C_N / H` exists over `k` only when `H` is Galois stable
(`CoverQuotient.map_torsionGalois_le`, splitlocal.tex l.98–106).

* `galoisConjHom_translateT_of_tower`: `σ` conjugates the translation by `t` into the translation
  by `σ t`, for a curve over a subfield `K` of `k` (`galoisConjHom_translateT` is the case
  `K = k`);
* `CoverQuotient.invariant_torsionGalois`: `π_Ω` is invariant under the translations by `σ H`;
* `CoverQuotient.translateT_comp_eq_self_iff`: the translations fixing `π_Ω` are those by `H`,
  from `descΩ` and the morphism of `exists_translateT_comp_eq_self_iff`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Limits
open scoped CategoryTheory.MonObj

namespace SectionConjecture.LocalCover

open Standard (galoisConj galoisConj_fst galoisConj_snd spec_map_galois_comp)

section Conjugation

variable {K : Type} [Field K] {X : SmoothProjCurve K} (𝒥 : X.AbelJacobiSystem)
  {k : Type} [Field k] [Algebra K k] (z : X.Point k) {Ω : Type} [Field Ω] [Algebra k Ω]
  [Algebra K Ω] [IsScalarTower K k Ω]

local notation "sΩ" => Spec.map (CommRingCat.ofHom (algebraMap k Ω))

/-- **Galois conjugation of a translation** of `(C_N)_Ω`: for `σ ∈ Aut(Ω/k)`, conjugating the
translation by `t ∈ J[N](Ω)` by `id × Spec σ` gives the translation by `σ t`. Here the curve is
defined over a subfield `K` of `k`; `galoisConjHom_translateT` is the case `K = k`. -/
theorem galoisConjHom_translateT_of_tower (σ : Ω ≃ₐ[k] Ω) {N : ℕ} (t : Torsion 𝒥 Ω N) :
    galoisConjHom σ (translateT 𝒥 z t) = translateT 𝒥 z (torsionGalois 𝒥 σ N t) := by
  let W := cover 𝒥 z N
  let g : coverΩ 𝒥 z Ω N ⟶ coverΩ 𝒥 z Ω N :=
    Over.homMk (galoisConj W σ) (by
      change galoisConj W σ ≫ pullback.snd W.hom sΩ ≫ sΩ = pullback.snd W.hom sΩ ≫ sΩ
      rw [← Category.assoc, galoisConj_snd, Category.assoc, spec_map_galois_comp])
  have hg_fst : g ≫ fstΩ 𝒥 z Ω N = fstΩ 𝒥 z Ω N := by
    apply Over.OverMorphism.ext
    exact galoisConj_fst W σ
  have hg_snd : g ≫ sndΩ 𝒥 z Ω N = sndΩ 𝒥 z Ω N ≫ SAV.specMap (σ : Ω →ₐ[k] Ω) := by
    apply Over.OverMorphism.ext
    exact galoisConj_snd W σ
  have hτ : g ≫ (Over.map sΩ).map (translateT 𝒥 z t) ≫ fstΩ 𝒥 z Ω N =
      (Over.map sΩ).map (translateT 𝒥 z (torsionGalois 𝒥 σ N t)) ≫ fstΩ 𝒥 z Ω N := by
    rw [map_translateΩ_fstΩ, map_translateΩ_fstΩ]
    refine hom_ext 𝒥 z ?_ ?_
    · simp only [Category.assoc, translateBy_toCurve, reassoc_of% hg_fst]
    · simp only [Category.assoc, translateBy_toJac, MonObj.comp_mul,
        reassoc_of% hg_fst, reassoc_of% hg_snd, specMap_comp_pointMorph]
      rfl
  apply hom_ext_projΩ
  apply Over.OverMorphism.ext
  change (galoisConjHom σ (translateT 𝒥 z t)).left ≫ pullback.fst W.hom sΩ =
    (translateT 𝒥 z (torsionGalois 𝒥 σ N t)).left ≫ pullback.fst W.hom sΩ
  dsimp only [W]
  simp only [galoisConjHom_left, Category.assoc, galoisConj_fst]
  exact congrArg Over.Hom.left hτ

end Conjugation

namespace CoverQuotient

variable {K : Type} [Field K] {X : SmoothProjCurve K} {𝒥 : X.AbelJacobiSystem}
  {k : Type} [Field k] [Algebra K k] {z : X.Point k} {Ω : Type} [Field Ω] [Algebra k Ω]
  [Algebra K Ω] [IsScalarTower K k Ω] {N : ℕ} {H : AddSubgroup (Torsion 𝒥 Ω N)}
  (q : CoverQuotient 𝒥 z Ω N H)

/-- **`π_Ω` is invariant under the conjugates of `H`** (splitlocal.tex l.21–33): for
`σ ∈ Aut(Ω/k)` and `t ∈ H`, the translation by `σ t` fixes `π_Ω`. Conjugate the invariance under
`t` by `id × Spec σ`: this fixes `π_Ω`, a base change from `k`, and turns the translation by `t`
into the one by `σ t` (`galoisConjHom_translateT_of_tower`). -/
theorem invariant_torsionGalois (σ : Ω ≃ₐ[k] Ω) {t : Torsion 𝒥 Ω N} (ht : t ∈ H) :
    translateT 𝒥 z (torsionGalois 𝒥 σ N t) ≫ (baseChangeOver k Ω).map q.π =
      (baseChangeOver k Ω).map q.π := by
  have hπ : galoisConjHom σ ((baseChangeOver k Ω).map q.π) = (baseChangeOver k Ω).map q.π :=
    (galoisConjHom_eq_self_iff σ _).2 (galoisConj_naturality q.π σ)
  have h := congrArg (galoisConjHom σ) (q.invariant t ht)
  rwa [galoisConjHom_comp, galoisConjHom_translateT_of_tower, hπ] at h

/-- **The translations fixing `π_Ω` are those by `H`** (splitlocal.tex l.21–33, where
`C_N → C_N / H` is the quotient by the free action of `H`): for `char k = 0`, `Ω` algebraically
closed and `N > 0`, the translation by `t ∈ J[N](Ω)` fixes `π_Ω : (C_N)_Ω → (C_N / H)_Ω` exactly
when `t ∈ H`. The morphism of `exists_translateT_comp_eq_self_iff`, fixed exactly by the
translations by `H`, factors through `π_Ω` by `descΩ`. -/
theorem translateT_comp_eq_self_iff [CharZero k] [IsAlgClosed Ω] (hN : 0 < N)
    (t : Torsion 𝒥 Ω N) :
    translateT 𝒥 z t ≫ (baseChangeOver k Ω).map q.π = (baseChangeOver k Ω).map q.π ↔ t ∈ H := by
  refine ⟨fun h ↦ ?_, q.invariant t⟩
  obtain ⟨V, F, hF⟩ := exists_translateT_comp_eq_self_iff (z := z) hN H
  rw [← hF, ← q.π_liftΩ F fun s hs ↦ (hF s).mpr hs, reassoc_of% h]

end CoverQuotient

end SectionConjecture.LocalCover
