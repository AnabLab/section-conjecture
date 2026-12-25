import SectionConjecture.PartI.DeckFibres
import SectionConjecture.PartI.RetainedFactor

/-!
# Galois conjugation moves points of `C_{n,K̄}` by conjugate deck transformations

Ingredients of `CoverTower.IsDeckLevel.apply_levelAut` (PartI/KummerDeck.lean; draft §5,
splitglobal.tex l.151–152: "The induced arithmetic action is that of the pointed cover").

* `specMap_left_comp_baseChangePoint`, `baseChangePoint_comp_galoisConj`: how an `L`-point
  `y_E` of `Y_E` (`baseChangePoint`) changes when `L` is moved by a `K`-embedding, and when the
  embedding `E → L` is twisted by `g ∈ Aut(E/K)`.
* `CoverTower.eq_of_baseChangePoint_comp_τ`: a point of `C_{n,K̄}` determines the deck
  transformation that moves it, as `φ_n ∘ τ_n(t) = φ_n + t`.
* `CoverTower.baseChangePoint_specMap_conj`: if `σ` moves a point `y` of `C_{n,K̄}` by `τ_n(t)`
  and `δ⁻¹ y` lies over the same point of `X` as `y`, then `δ σ δ⁻¹` moves `y` by
  `τ_n(g t)`, where `g` is the action of `δ` on `K̄`.
-/

noncomputable section

namespace SectionConjecture

open AlgebraicGeometry CategoryTheory Limits TauCeti TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.AbelianVariety
open scoped CategoryTheory.MonObj

section BaseChangePoint

variable {K E L L' : Type} [Field K] [Field E] [Algebra K E] [Field L] [Algebra K L] [Field L']
  [Algebra K L'] {Y : Over (Spec (.of K))}

/-- Moving the field of an `L`-point `y_E` of `Y_E` along `f : L → L'` gives the `L'`-point of
`f ∘ y`, over the composite embedding `f ∘ κ` of `E`. -/
theorem specMap_left_comp_baseChangePoint (κ : E →ₐ[K] L) (f : L →ₐ[K] L')
    (y : SAV.spec K L ⟶ Y) :
    (SAV.specMap f).left ≫ baseChangePoint κ y =
      baseChangePoint (f.comp κ) (SAV.specMap f ≫ y) := by
  apply pullback.hom_ext
  · rw [Category.assoc, baseChangePoint, baseChangePoint, pullback.lift_fst, pullback.lift_fst]
    rfl
  · rw [Category.assoc, baseChangePoint, baseChangePoint, pullback.lift_snd, pullback.lift_snd,
      SAV.specMap_comp]
    rfl

/-- Twisting the embedding `κ : E → L` by `g ∈ Aut(E/K)` moves the `L`-point `y_E` of `Y_E` by
`galoisConj g = id_Y × Spec g`. -/
theorem baseChangePoint_comp_galoisConj (κ : E →ₐ[K] L) (g : E ≃ₐ[K] E)
    (y : SAV.spec K L ⟶ Y) :
    baseChangePoint κ y ≫ Standard.galoisConj Y g = baseChangePoint (κ.comp g.toAlgHom) y := by
  apply pullback.hom_ext
  · rw [Category.assoc, Standard.galoisConj_fst, baseChangePoint, baseChangePoint,
      pullback.lift_fst, pullback.lift_fst]
  · rw [Category.assoc, Standard.galoisConj_snd, baseChangePoint, baseChangePoint,
      pullback.lift_snd_assoc, pullback.lift_snd, SAV.specMap_comp]
    rfl

end BaseChangePoint

variable {K F : Type} [Field K] [Field F] [Algebra K F]

local notation "K̄" => AlgebraicClosure K
local notation "sK̄" => Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))

namespace CoverTower

variable {f : GK K F → Pi1 K F} {p : ℕ} [Fact p.Prime] (𝒞 : CoverTower f p)

/-- **A point of `C_{n,K̄}` determines the deck transformation that moves it.** If
`τ_n(t) ∘ y = τ_n(t') ∘ y` for an `L`-point `y` of `C_{n,K̄}`, then `t = t'`: applying `φ_n` gives
`φ_n(y) + t = φ_n(y) + t'` in `J_X(L)`, and `J_X(K̄) → J_X(L)` is injective
(`PointKummer.map_injective`). -/
theorem eq_of_baseChangePoint_comp_τ (n : ℕ) {L : Type} [Field L] [Algebra K L]
    (κ : K̄ →ₐ[K] L) (y : SAV.spec K L ⟶ (𝒞.C n).toOver) {t t' : 𝒞.Deck n}
    (h : baseChangePoint κ y ≫ (𝒞.τ n t).hom.left = baseChangePoint κ y ≫ (𝒞.τ n t').hom.left) :
    t = t' := by
  -- `Spec L` over `K̄` through `κ`.
  let Y : Over (Spec (.of K̄)) := Over.mk (SAV.specMap κ).left
  let z : Y ⟶ (𝒞.C n).baseChange K̄ := Over.homMk (baseChangePoint κ y) (pullback.lift_snd _ _ _)
  have hτ (s : 𝒞.Deck n) : (Over.map sK̄).map (z ≫ (𝒞.τ n s).hom) ≫ 𝒞.φ n =
      ((Over.map sK̄).map z ≫ 𝒞.φ n) * (toSpecOver Y ≫ 𝒞.deckPt s) := by
    have hs : (Over.map sK̄).map (𝒞.τ n s).hom ≫ 𝒞.φ n =
        𝒞.φ n * (toSpecOver _ ≫ 𝒞.deckPt s) := 𝒞.τ_φ n s
    rw [Functor.map_comp, Category.assoc, hs, MonObj.comp_mul, map_toSpecOver_assoc]
  have hz : z ≫ (𝒞.τ n t).hom = z ≫ (𝒞.τ n t').hom := by
    ext1
    exact h
  have h1 : toSpecOver Y ≫ 𝒞.deckPt t = toSpecOver Y ≫ 𝒞.deckPt t' :=
    mul_left_cancel ((hτ t).symm.trans ((congrArg (fun w ↦ (Over.map sK̄).map w ≫ 𝒞.φ n) hz).trans
      (hτ t')))
  let g : SAV.spec K L ⟶ (Over.map sK̄).obj Y := Over.homMk (𝟙 _) (by
    change 𝟙 _ ≫ (SAV.specMap κ).left ≫ sK̄ = _
    rw [Category.id_comp]
    exact (SAV.specMap κ).w)
  have hg : g ≫ toSpecOver Y = SAV.specMap κ := by
    ext1
    exact Category.id_comp _
  have h2 : (ofTC 𝒞.𝒥X.J).map κ ((Multiplicative.toAdd t : TateModuleLevel p _ n) :
      (ofTC 𝒞.𝒥X.J).Point K̄) = (ofTC 𝒞.𝒥X.J).map κ ((Multiplicative.toAdd t' :
        TateModuleLevel p _ n) : (ofTC 𝒞.𝒥X.J).Point K̄) := by
    change Additive.ofMul (SAV.specMap κ ≫ 𝒞.deckPt t) =
      Additive.ofMul (SAV.specMap κ ≫ 𝒞.deckPt t')
    rw [← hg, Category.assoc, Category.assoc, h1]
  exact Multiplicative.toAdd.injective
    (Subtype.ext (PointKummer.map_injective (ofTC 𝒞.𝒥X.J) κ κ.toRingHom.injective h2))

/-- **Conjugate automorphisms move a point by conjugate deck transformations.** Let `y` be an
`L`-point of `C_n`, viewed in `C_{n,K̄}` through `κ : K̄ → L`, and let `σ, δ ∈ Aut(L/K)`, where `σ`
is trivial on `K̄` and `δ` acts on `K̄` as `g` (`δ ∘ κ = κ ∘ g`). If `σ y = τ_n(t) y` and `δ⁻¹ y`
lies over the same point of `X` as `y`, then `(δ σ δ⁻¹) y = τ_n(g t) y`.

Proof. `δ⁻¹ y = τ_n(c) y` for some `c` (`exists_τ_of_comp_π_eq`). As `σ` fixes `K̄`,
`σ δ⁻¹ y = τ_n(t) τ_n(c) y`, and applying `δ` turns `τ_n(c) y = δ⁻¹ y` back into `y`, with the
`K̄`-structure twisted by `g` (`specMap_left_comp_baseChangePoint`,
`baseChangePoint_comp_galoisConj`). So `(δ σ δ⁻¹) y = g τ_n(t) g⁻¹ y`, the Galois conjugate,
which is `τ_n(g t) y` (`galoisConjAut_τ`). -/
theorem baseChangePoint_specMap_conj [CharZero K] (hF : IsCurveFunctionField K F)
    (hcont : Continuous f) (hres : ∀ g, pi1Res K F (f g) = g)
    (hab : ∀ g h n, f (g * h) * (f g * f h)⁻¹ ∈ abelianLevel K F p n) (n : ℕ)
    {L : Type} [Field L] [Algebra K L] (κ : K̄ →ₐ[K] L) {δ σ : L ≃ₐ[K] L} {g : K̄ ≃ₐ[K] K̄}
    (hδ : δ.toAlgHom.comp κ = κ.comp g.toAlgHom) (hσ : σ.toAlgHom.comp κ = κ)
    (y : SAV.spec K L ⟶ (𝒞.C n).toOver)
    (hy : SAV.specMap δ⁻¹.toAlgHom ≫ y ≫ 𝒞.π n = y ≫ 𝒞.π n) {t : 𝒞.Deck n}
    (ht : baseChangePoint κ (SAV.specMap σ.toAlgHom ≫ y) =
      baseChangePoint κ y ≫ (𝒞.τ n t).hom.left) :
    baseChangePoint κ (SAV.specMap (δ * σ * δ⁻¹).toAlgHom ≫ y) =
      baseChangePoint κ y ≫ (𝒞.τ n (𝒞.galLevel g n t)).hom.left := by
  obtain ⟨c, hc⟩ := 𝒞.exists_τ_of_comp_π_eq hF hcont hres hab n κ y
    (SAV.specMap δ⁻¹.toAlgHom ≫ y) (by rw [Category.assoc, hy])
  have hspec : SAV.specMap (δ * σ * δ⁻¹).toAlgHom =
      SAV.specMap δ.toAlgHom ≫ SAV.specMap σ.toAlgHom ≫ SAV.specMap δ⁻¹.toAlgHom := by
    rw [← SAV.specMap_comp, ← SAV.specMap_comp]
    rfl
  have hδδ : SAV.specMap δ.toAlgHom ≫ SAV.specMap δ⁻¹.toAlgHom = 𝟙 _ := by
    rw [← SAV.specMap_comp, ← SAV.specMap_id]
    congr 1
    ext x
    exact δ.apply_symm_apply x
  have hκ : δ.toAlgHom.comp (κ.comp g⁻¹.toAlgHom) = κ := by
    rw [← AlgHom.comp_assoc, hδ, AlgHom.comp_assoc]
    ext x
    exact congrArg κ (g.apply_symm_apply x)
  -- `σ` fixes `K̄`, so it commutes with taking the point of `C_{n,K̄}`.
  have hσy (z : SAV.spec K L ⟶ (𝒞.C n).toOver) :
      baseChangePoint κ (SAV.specMap σ.toAlgHom ≫ z) =
        (SAV.specMap σ.toAlgHom).left ≫ baseChangePoint κ z := by
    rw [specMap_left_comp_baseChangePoint, hσ]
  have hcomm : (𝒞.τ n t).hom.left ≫ (𝒞.τ n c).hom.left =
      (𝒞.τ n c).hom.left ≫ (𝒞.τ n t).hom.left := by
    have h := congrArg (fun e : Aut ((𝒞.C n).baseChange K̄) ↦ e.hom.left)
      ((map_mul (𝒞.τ n) c t).symm.trans ((congrArg (𝒞.τ n) (mul_comm c t)).trans
        (map_mul (𝒞.τ n) t c)))
    exact h
  have hconj := congrArg (fun e : Aut ((𝒞.C n).baseChange K̄) ↦ e.hom.left)
    (𝒞.galoisConjAut_τ hF hcont hres hab g n t)
  simp only [galoisConjAut_hom, galoisConjHom_left] at hconj
  calc baseChangePoint κ (SAV.specMap (δ * σ * δ⁻¹).toAlgHom ≫ y)
      = baseChangePoint (δ.toAlgHom.comp (κ.comp g⁻¹.toAlgHom))
          (SAV.specMap δ.toAlgHom ≫ SAV.specMap σ.toAlgHom ≫ SAV.specMap δ⁻¹.toAlgHom ≫ y) := by
        rw [hκ, hspec, Category.assoc, Category.assoc]
    _ = (SAV.specMap δ.toAlgHom).left ≫ (SAV.specMap σ.toAlgHom).left ≫
          baseChangePoint κ y ≫ (𝒞.τ n c).hom.left ≫
            Standard.galoisConj (𝒞.C n).toOver g⁻¹ := by
        rw [← specMap_left_comp_baseChangePoint, ← baseChangePoint_comp_galoisConj, hσy, hc]
        simp only [Category.assoc]
    _ = (SAV.specMap δ.toAlgHom).left ≫ baseChangePoint κ (SAV.specMap δ⁻¹.toAlgHom ≫ y) ≫
          (𝒞.τ n t).hom.left ≫ Standard.galoisConj (𝒞.C n).toOver g⁻¹ := by
        rw [← reassoc_of% (hσy y), ht, hc, Category.assoc, reassoc_of% hcomm]
        simp only [Category.assoc]
    _ = baseChangePoint κ y ≫ Standard.galoisConj (𝒞.C n).toOver g ≫ (𝒞.τ n t).hom.left ≫
          Standard.galoisConj (𝒞.C n).toOver g⁻¹ := by
        rw [reassoc_of% (specMap_left_comp_baseChangePoint κ δ.toAlgHom), hδ,
          ← Category.assoc (SAV.specMap δ.toAlgHom), hδδ, Category.id_comp,
          ← reassoc_of% (baseChangePoint_comp_galoisConj κ g y)]
    _ = baseChangePoint κ y ≫ (𝒞.τ n (𝒞.galLevel g n t)).hom.left := by
        rw [← hconj]

end CoverTower

end SectionConjecture
