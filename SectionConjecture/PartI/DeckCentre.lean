import SectionConjecture.PartI.KummerGalois
import SectionConjecture.PartI.RetainedComparison

/-!
# Deck transformations move centres of places and Abel–Jacobi values

Ingredients of `CoverTower.map_abelSum_transport` (`KummerTranslation.lean`; draft §5,
splitglobal.tex l.141–151: "Kummer theory on the curve", "compatible with the deck action up to
inversion"). Let `σ ∈ Gal(Ω/F)` move the generic point of `C_{n,K̄}` by an automorphism `g`, and
let `φ` be the action of `σ⁻¹` on `K̄ · F_n`.

* `SmoothProjCurve.baseChangeProj_comp`, `SmoothProjCurve.baseChangeProj_id` and
  `SmoothProjCurve.baseChangePoint_comp_baseChangeProj`: the projections `W_{L'} → W_L` compose.
* `SmoothProjCurve.baseChangeTransport`: an endomorphism of `W_{L'}` transported to `W_L` along
  `L ≃ L'`; `SmoothProjCurve.rationalPointOfSpec_specMap_left` compares the points of `X_L` and
  of `X_{L'}`.
* `AbelianVariety.endPointHom_symm_apply`: `endPointHom` read through
  `baseChangeAbVarPointEquiv`.
* `ConstantExtension.rationalPointOfSpec_tensorCentre_equiv`: if `φ` and an endomorphism `g` of
  `X_k` agree on the generic point, then `g` moves the centre of a place `R` to that of `φ R`
  (R. Hartshorne, *Algebraic geometry*, Chapter I, Corollary 6.12).
* `SmoothProjCurve.AbelJacobiSystem.map_abelValue_of_baseChangeProj` and
  `SmoothProjCurve.AbelJacobiSystem.abelValue_pushforwardAt`: Abel–Jacobi values under base change,
  and under an endomorphism `π` of `X_{K̄}`: `AJ(π w) = π_* AJ(w) + AJ(π y₀)`.
* `CoverTower.specMap_tensorGenericPoint_baseChangeTransport`: `φ` and `g` agree on the generic
  point of `C_n` over `Kbar K F`. So `φ` moves the Abel–Jacobi values of the places of `K̄ · F_n`
  by `g_*`, up to a constant (`CoverTower.map_coverAbel_equivOfRingEquiv`).
-/

noncomputable section

namespace SectionConjecture

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry

namespace SmoothProjCurve

section BaseChangeProj

variable {K L L' L'' : Type} [Field K] [Field L] [Algebra K L] [Field L'] [Algebra K L']
  [Field L''] [Algebra K L''] (W : Over (Spec (.of K)))

/-- The projections `W_{L''} → W_{L'} → W_L` compose to the projection along `j ∘ i`. -/
@[reassoc]
theorem baseChangeProj_comp (i : L →ₐ[K] L') (j : L' →ₐ[K] L'') :
    baseChangeProj W j ≫ baseChangeProj W i = baseChangeProj W (j.comp i) := by
  refine bc_ext ?_ ?_
  · simp only [Category.assoc, baseChangeProj_bcFst]
  · rw [Category.assoc, baseChangeProj_hom, baseChangeProj_hom_assoc, baseChangeProj_hom,
      ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rfl

/-- The projection along the identity is the identity. -/
theorem baseChangeProj_id : baseChangeProj W (AlgHom.id K L) = 𝟙 _ := by
  refine bc_ext ?_ ?_
  · rw [baseChangeProj_bcFst, Category.id_comp]
  · rw [baseChangeProj_hom, Category.id_comp]
    exact (congrArg (_ ≫ ·) (Spec.map_id _)).trans (Category.comp_id _)

/-- **An endomorphism of `W_{L'}` transported to `W_L`** along `ι : L ≃ₐ[K] L'`: the composite
`W_L → W_{L'} → W_{L'} → W_L` of `g` with the projections along `ι⁻¹` and `ι`. -/
def baseChangeTransport (ι : L ≃ₐ[K] L')
    (g : (baseChangeOver K L').obj W ⟶ (baseChangeOver K L').obj W) :
    (baseChangeOver K L).obj W ⟶ (baseChangeOver K L).obj W :=
  Over.homMk (baseChangeProj W ι.symm.toAlgHom ≫ g.left ≫ baseChangeProj W ι.toAlgHom) (by
    rw [Category.assoc, Category.assoc, baseChangeProj_hom, Over.w_assoc, baseChangeProj_hom_assoc,
      ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    change _ ≫ Spec.map (CommRingCat.ofHom (ι.symm.toAlgHom.comp ι.toAlgHom).toRingHom) = _
    rw [AlgEquiv.symm_comp]
    exact (congrArg (_ ≫ ·) (Spec.map_id _)).trans (Category.comp_id _))

/-- The transport of `g` lies over `g`: `W_L → W_{L'}` intertwines them. -/
@[reassoc]
theorem baseChangeTransport_left_comp (ι : L ≃ₐ[K] L')
    (g : (baseChangeOver K L').obj W ⟶ (baseChangeOver K L').obj W) :
    (baseChangeTransport W ι g).left ≫ baseChangeProj W ι.symm.toAlgHom =
      baseChangeProj W ι.symm.toAlgHom ≫ g.left := by
  change (baseChangeProj W ι.symm.toAlgHom ≫ g.left ≫ baseChangeProj W ι.toAlgHom) ≫ _ = _
  rw [Category.assoc, Category.assoc, baseChangeProj_comp, AlgEquiv.comp_symm, baseChangeProj_id,
    Category.comp_id]

end BaseChangeProj

section Points

variable {K L L' : Type} [Field K] [Field L] [Algebra K L] [Field L'] [Algebra K L']

/-- The point `Spec L' → Spec L → X` of `X_{L'}`, for `ι : L ≃ₐ[K] L'`, is the point of `X_L`
moved by the projection along `ι⁻¹`. -/
theorem rationalPointOfSpec_specMap_left (X : SmoothProjCurve K) (ι : L ≃ₐ[K] L')
    (P : SAV.spec K L ⟶ X.toOver) :
    (X.rationalPointOfSpec (SAV.specMap ι.toAlgHom ≫ P)).left =
      (SAV.specMap ι.toAlgHom).left ≫ (X.rationalPointOfSpec P).left ≫
        baseChangeProj X.toOver ι.symm.toAlgHom := by
  refine bc_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, baseChangeProj_bcFst, rationalPointOfSpec_left,
      rationalPointOfSpec_left]
    simp only [baseChangePoint, pullback.lift_fst, Over.comp_left]
  · rw [Category.assoc, Category.assoc, baseChangeProj_hom,
      Over.w_assoc (X.rationalPointOfSpec P), Over.w (X.rationalPointOfSpec _)]
    change 𝟙 _ = (SAV.specMap ι.toAlgHom).left ≫ 𝟙 _ ≫ _
    rw [Category.id_comp, AV.specMap_left, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    change 𝟙 _ = Spec.map (CommRingCat.ofHom (ι.toAlgHom.comp ι.symm.toAlgHom).toRingHom)
    rw [AlgEquiv.comp_symm]
    exact (Spec.map_id _).symm

/-- An `M`-point of `W_{L'}` (along `j : L' → M`) projects to the `M`-point of `W_L` along
`j ∘ i`. -/
@[reassoc]
theorem baseChangePoint_comp_baseChangeProj {M : Type} [Field M] [Algebra K M]
    {W : Over (Spec (.of K))} (i : L →ₐ[K] L') (j : L' →ₐ[K] M) (y : SAV.spec K M ⟶ W) :
    baseChangePoint j y ≫ baseChangeProj W i = baseChangePoint (j.comp i) y := by
  refine bc_ext ?_ ?_
  · simp only [Category.assoc, baseChangeProj_bcFst, baseChangePoint, pullback.lift_fst]
  · rw [Category.assoc, baseChangeProj_hom]
    simp only [baseChangePoint]
    erw [pullback.lift_snd_assoc, pullback.lift_snd]
    rw [SAV.specMap_comp, Over.comp_left]
    rfl

end Points

end SmoothProjCurve

namespace AbelianVariety

variable {K : Type} [Field K]

local notation "K̄" => AlgebraicClosure K

/-- The two identifications of `J_{K̄}(K̄)` with `J(K̄)` agree: `AV.baseChangePointEquiv` and the
inverse of `baseChangeAbVarPointEquiv` both compose with the projection `J_{K̄} → J`. -/
theorem baseChangePointEquiv_eq_symm (J : AbelianVariety K)
    (x : ((ofTC J).baseChange K̄).Point K̄) :
    AV.baseChangePointEquiv (k := K̄) (ofTC J) K̄ x =
      (baseChangeAbVarPointEquiv (E := K̄) (L := K̄) J).symm x := by
  apply Additive.toMul.injective
  apply Over.OverMorphism.ext
  exact (AV.baseChangePointEquiv_left (ofTC J) K̄ x).trans
    (baseChangeAbVarPointEquiv_symm_left J x).symm

/-- `endPointHom` read through `baseChangeAbVarPointEquiv`: on the image of a point of `J_{K̄}`
it is the image of the point map. -/
theorem endPointHom_symm_apply (J : AbelianVariety K) (E : J.baseChange K̄ ⟶ J.baseChange K̄)
    (x : (ofTC (J.baseChange K̄)).Point K̄) :
    endPointHom J E ((baseChangeAbVarPointEquiv (E := K̄) (L := K̄) J).symm x) =
      (baseChangeAbVarPointEquiv (E := K̄) (L := K̄) J).symm (pointHom E K̄ x) := by
  have h (y : ((ofTC J).baseChange K̄).Point K̄) :
      endPointHom J E (AV.baseChangePointEquiv (ofTC J) K̄ y) =
        AV.baseChangePointEquiv (ofTC J) K̄ (pointHom E K̄ y) := by
    change AV.baseChangePointEquiv (ofTC J) K̄ (pointHom E K̄
      ((AV.baseChangePointEquiv (ofTC J) K̄).symm (AV.baseChangePointEquiv (ofTC J) K̄ y))) = _
    rw [AddEquiv.symm_apply_apply]
  exact (congrArg (endPointHom J E) (baseChangePointEquiv_eq_symm J x)).symm.trans
    ((h x).trans (baseChangePointEquiv_eq_symm J _))

end AbelianVariety

namespace ConstantExtension

open scoped TensorProduct

variable {K E k L : Type} [Field K] [Field E] [Algebra K E] [Field k] [Algebra K k]
  [Field L] [Algebra k L] [Algebra (k ⊗[K] E) L] [IsScalarTower k (k ⊗[K] E) L]

/-- `rationalPointOfSpec_tensorCentre_left` for `baseChangePoint`, whose source is `Spec k` itself.
Stated this way, it does not make the kernel compare the unit of `Over (Spec k)` with
`SAV.spec k k`, which is slow. -/
private theorem baseChangePoint_tensorCentre [IsAlgClosed k] {X : SmoothProjCurve K}
    (η : SAV.spec K E ⟶ X.toOver) (hL : TauCeti.IsFunctionField k L) (R : TauCeti.Place k L)
    (l : SAV.spec k R.integers ⟶ X.baseChange k)
    (hl : SAV.specMap (IsScalarTower.toAlgHom k R.integers L) ≫ l = tensorGenericPoint η)
    (r : R.integers →ₐ[k] k) (hr : IsLocalHom r.toRingHom) :
    baseChangePoint (AlgHom.id K k) (tensorCentre η hL R) = (SAV.specMap r).left ≫ l.left := by
  refine bc_ext ?_ ?_
  · rw [Category.assoc]
    simp only [baseChangePoint, pullback.lift_fst]
    exact tensorCentre_left_eq η hL R l hl r hr
  · rw [Category.assoc, Over.w l, Over.w (SAV.specMap r)]
    simp only [baseChangePoint]
    erw [pullback.lift_snd]
    rw [SAV.specMap_id, Over.id_left]
    exact (Spec.map_id _).symm

/-- **The centre of a place, as a point of `X_k`, is read off any lift of the generic point**:
for a lift `l : Spec O_R → X_k` of the generic point and a local `k`-algebra map `r : O_R → k`,
it is `Spec k → Spec O_R → X_k` (`tensorCentre_left_eq`). -/
theorem rationalPointOfSpec_tensorCentre_left [IsAlgClosed k] {X : SmoothProjCurve K}
    (η : SAV.spec K E ⟶ X.toOver) (hL : TauCeti.IsFunctionField k L) (R : TauCeti.Place k L)
    (l : SAV.spec k R.integers ⟶ X.baseChange k)
    (hl : SAV.specMap (IsScalarTower.toAlgHom k R.integers L) ≫ l = tensorGenericPoint η)
    (r : R.integers →ₐ[k] k) (hr : IsLocalHom r.toRingHom) :
    (X.rationalPointOfSpec (tensorCentre η hL R)).left = (SAV.specMap r).left ≫ l.left :=
  (SmoothProjCurve.rationalPointOfSpec_left _ _).trans
    (baseChangePoint_tensorCentre η hL R l hl r hr)

/-- **Automorphisms of `X_k` move the centres of places** (R. Hartshorne, *Algebraic geometry*,
GTM 52, Springer, 1977, Chapter I, Corollary 6.12). Let `φ` be a `k`-automorphism of `L` and `g`
an endomorphism of `X_k` with `g ∘ ξ ∘ Spec φ = ξ` for the generic point `ξ` of `X_k`
(`tensorGenericPoint`). Then the centre of the place `φ R` is `g` of the centre of `R`:
`Spec O_{φ R} ≅ Spec O_R → X_k → X_k` lifts the generic point
(`rationalPointOfSpec_tensorCentre_left`). -/
theorem rationalPointOfSpec_tensorCentre_equiv [IsAlgClosed k] {X : SmoothProjCurve K}
    (η : SAV.spec K E ⟶ X.toOver) (hL : TauCeti.IsFunctionField k L) (φ : L ≃ₐ[k] L)
    (g : X.baseChange k ⟶ X.baseChange k)
    (hg : SAV.specMap φ.toAlgHom ≫ tensorGenericPoint η ≫ g = tensorGenericPoint η)
    (R : TauCeti.Place k L) :
    X.rationalPointOfSpec (tensorCentre η hL (TauCeti.Place.equivOfRingEquiv (RingEquiv.refl k)
        φ.toRingEquiv (fun c ↦ φ.commutes c) R)) =
      X.rationalPointOfSpec (tensorCentre η hL R) ≫ g := by
  set R' := TauCeti.Place.equivOfRingEquiv (RingEquiv.refl k) φ.toRingEquiv
    (fun c ↦ φ.commutes c) R
  have : IsProper (X.baseChange k).hom := (X.baseChangeModel k).proper
  obtain ⟨l, hl⟩ := exists_valuativeLift R.integers (tensorGenericPoint (k := k) (L := L) η)
  obtain ⟨r, hr⟩ := exists_isLocalHom_residue hL R
  let e : R.integers ≃ₐ[k] R'.integers :=
    AlgEquiv.ofRingEquiv (f := TauCeti.Place.integersEquivOfRingEquiv (RingEquiv.refl k)
      φ.toRingEquiv (fun c ↦ φ.commutes c) R) fun c ↦ Subtype.ext (φ.commutes c)
  have he : (IsScalarTower.toAlgHom k R'.integers L).comp e.toAlgHom =
      φ.toAlgHom.comp (IsScalarTower.toAlgHom k R.integers L) := AlgHom.ext fun _ ↦ rfl
  have hl' : SAV.specMap (IsScalarTower.toAlgHom k R'.integers L) ≫ SAV.specMap e.toAlgHom ≫ l ≫ g =
      tensorGenericPoint η := by
    rw [← Category.assoc, ← SAV.specMap_comp, he, SAV.specMap_comp, Category.assoc,
      ← Category.assoc (SAV.specMap _) l, hl]
    exact hg
  have hr' : IsLocalHom (r.comp e.symm.toAlgHom).toRingHom := ⟨fun a ha ↦ by
    have h1 : IsUnit (e.symm a) := hr.map_nonunit _ ha
    simpa using h1.map e⟩
  have hre : (r.comp e.symm.toAlgHom).comp e.toAlgHom = r :=
    AlgHom.ext fun a ↦ congrArg r (e.symm_apply_apply a)
  -- The same over `Spec k` itself (`baseChangePoint_tensorCentre`).
  have key : baseChangePoint (AlgHom.id K k) (tensorCentre η hL R') =
      baseChangePoint (AlgHom.id K k) (tensorCentre η hL R) ≫ g.left := by
    rw [baseChangePoint_tensorCentre η hL R' _ hl' _ hr',
      baseChangePoint_tensorCentre η hL R l hl r hr]
    simp only [Over.comp_left, Category.assoc]
    rw [← Category.assoc, ← Over.comp_left, ← SAV.specMap_comp, hre]
  ext1
  rw [Over.comp_left, SmoothProjCurve.rationalPointOfSpec_left,
    SmoothProjCurve.rationalPointOfSpec_left]
  exact key

end ConstantExtension

namespace SmoothProjCurve.AbelJacobiSystem

open scoped CategoryTheory.MonObj

variable {K : Type} [Field K] {X : SmoothProjCurve K}

local notation "K̄" => AlgebraicClosure K

/-- **Abel–Jacobi values under base change**: if `y' ∈ X(F')` lies over `y ∈ X(F)` along
`i : F → F'`, then `i` carries the value `AJ_y(w)` to `AJ_{y'}(i(w))` (`map_abelValue`,
`abelJacobi_baseChange`). -/
theorem map_abelValue_of_baseChangeProj {F F' : Type} [Field F] [Algebra K F] [Field F']
    [Algebra K F'] (𝒥 : X.AbelJacobiSystem) (i : F →ₐ[K] F') {y : X.Point F} {y' : X.Point F'}
    (hy : y'.left ≫ baseChangeProj X.toOver i =
      Spec.map (CommRingCat.ofHom i.toRingHom) ≫ y.left)
    (w : SAV.spec K F ⟶ X.toOver) :
    (ofTC 𝒥.J).map i (abelValue (ofTC 𝒥.J) (𝒥.abelJacobi F y) (AlgHom.id K F) w) =
      abelValue (ofTC 𝒥.J) (𝒥.abelJacobi F' y') (AlgHom.id K F') (SAV.specMap i ≫ w) := by
  refine (map_abelValue (ofTC 𝒥.J) _ (AlgHom.id K F) i i (AlgHom.comp_id i) w).trans ?_
  have hb : baseChangePoint i (SAV.specMap i ≫ w) =
      baseChangePoint (AlgHom.id K F') (SAV.specMap i ≫ w) ≫ baseChangeProj X.toOver i :=
    (baseChangePoint_comp_baseChangeProj i (AlgHom.id K F') _).symm
  apply congrArg Additive.ofMul
  ext1
  simp only [baseChangeValue, Over.homMk_left]
  rw [hb, Category.assoc]
  exact congrArg (baseChangePoint (AlgHom.id K F') (SAV.specMap i ≫ w) ≫ ·)
    (𝒥.abelJacobi_baseChange F F' i y y' hy)

/-- **Abel–Jacobi values under an endomorphism `π` of `X_{K̄}`**: `AJ(π w) = π_* AJ(w) + AJ(π y₀)`
for the Abel–Jacobi map based at `y₀`. Here `π_*` is the pushforward
(`abelJacobi_pushforwardAt`: `AJ_{y₀}(π w)` is `π_* AJ_{y₀}(w)` for the map based at `π y₀`), and
moving the base point to `π y₀` translates by `AJ_{y₀}(π y₀)` (`abelJacobi_translate`). -/
theorem abelValue_pushforwardAt (𝒥 : X.AbelJacobiSystem) (y₀ : X.Point K̄)
    (π : X.baseChange K̄ ⟶ X.baseChange K̄) {q w w' : SAV.spec K K̄ ⟶ X.toOver}
    (hq : X.rationalPointOfSpec q = y₀ ≫ π)
    (hw : X.rationalPointOfSpec w' = X.rationalPointOfSpec w ≫ π) :
    abelValue (ofTC 𝒥.J) (𝒥.abelJacobi K̄ y₀) (AlgHom.id K K̄) w' =
      AbelianVariety.endPointHom 𝒥.J (𝒥.pushforwardAt 𝒥 K̄ π y₀)
          (abelValue (ofTC 𝒥.J) (𝒥.abelJacobi K̄ y₀) (AlgHom.id K K̄) w) +
        abelValue (ofTC 𝒥.J) (𝒥.abelJacobi K̄ y₀) (AlgHom.id K K̄) q := by
  rw [abelValue_id_eq, abelValue_id_eq, abelValue_id_eq]
  refine Eq.trans ?_ (congrArg (· + _) (AbelianVariety.endPointHom_symm_apply 𝒥.J _ _).symm)
  refine Eq.trans ?_ (map_add (baseChangeAbVarPointEquiv (E := K̄) (L := K̄) 𝒥.J).symm _ _)
  refine congrArg (baseChangeAbVarPointEquiv (E := K̄) (L := K̄) 𝒥.J).symm ?_
  apply Additive.toMul.injective
  change CartesianMonoidalCategory.toUnit (SAV.spec K̄ K̄) ≫ X.rationalPointOfSpec w' ≫
      𝒥.abelJacobi K̄ y₀ =
    (CartesianMonoidalCategory.toUnit (SAV.spec K̄ K̄) ≫ X.rationalPointOfSpec w ≫
      𝒥.abelJacobi K̄ y₀ ≫ AbelianVariety.Hom.toOverHom (𝒥.pushforwardAt 𝒥 K̄ π y₀)) *
    (CartesianMonoidalCategory.toUnit (SAV.spec K̄ K̄) ≫ X.rationalPointOfSpec q ≫
      𝒥.abelJacobi K̄ y₀)
  rw [abelJacobi_pushforwardAt, 𝒥.abelJacobi_translate K̄ y₀ (y₀ ≫ π), hw, hq]
  simp only [GrpObj.comp_div, CartesianMonoidalCategory.comp_toUnit_assoc, Category.assoc]
  exact (div_mul_cancel _ _).symm

end SmoothProjCurve.AbelJacobiSystem

section Generic

variable {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero K] {f : GK K F → Pi1 K F}
  {p : ℕ} [Fact p.Prime] (𝒞 : CoverTower f p) (ι : Kbar K F ≃ₐ[K] AlgebraicClosure K)

omit [CharZero K] in
/-- **`φ` and `g` on the generic point of `C_n` over `Kbar K F`.** Let `σ ∈ Gal(Ω/F)` move the
generic point `Spec Ω → C_{n,K̄}` (through `F_n ⊆ Ω`, and `K̄ ≅ Kbar K F ⊆ Ω` along `ι`) by the
automorphism `g` of `C_{n,K̄}`, as in `CoverTower.IsDeckLevel`, and let `φ` be the action of `σ⁻¹`
on `K̄ · F_n`. Then the generic point `ξ : Spec(K̄ · F_n) → C_{n, Kbar K F}`
(`ConstantExtension.tensorGenericPoint`) satisfies `g' ∘ ξ ∘ Spec φ = ξ`, where `g'` is `g`
transported along `ι` (`SmoothProjCurve.baseChangeTransport`). Both sides agree after
`Spec Ω → Spec(K̄ · F_n)`, which is dominant, and `C_{n, Kbar K F}` is separated. -/
theorem CoverTower.specMap_tensorGenericPoint_baseChangeTransport (n : ℕ) {σ : Gal(Ω F/F)}
    {g : Aut ((𝒞.C n).baseChange (AlgebraicClosure K))}
    (hg : baseChangePoint ((Kbar K F).val.comp ι.symm.toAlgHom)
        (SAV.specMap ((σ.restrictScalars K).toAlgHom) ≫
          SAV.specMap ((coverField f p n).val.restrictScalars K) ≫ 𝒞.ηC n) =
      baseChangePoint ((Kbar K F).val.comp ι.symm.toAlgHom)
          (SAV.specMap ((coverField f p n).val.restrictScalars K) ≫ 𝒞.ηC n) ≫ g.hom.left)
    (φ : coverGeomField f p n ≃ₐ[Kbar K F] coverGeomField f p n)
    (hφ : ∀ z, (φ z : Ω F) = σ⁻¹ z) :
    SAV.specMap φ.toAlgHom ≫ ConstantExtension.tensorGenericPoint (k := Kbar K F)
        (L := coverGeomField f p n) (𝒞.ηC n) ≫
        SmoothProjCurve.baseChangeTransport (𝒞.C n).toOver ι g.hom =
      ConstantExtension.tensorGenericPoint (𝒞.ηC n) := by
  set ξ := SAV.specMap ((coverField f p n).val.restrictScalars K) ≫ 𝒞.ηC n
  set σ' := ((σ⁻¹ : Gal(Ω F/F)).restrictScalars K).toAlgHom
  set incl := Spec.map (CommRingCat.ofHom (algebraMap (coverGeomField f p n) (Ω F)))
  -- `σ⁻¹` fixes the constants, as `φ` does.
  have hσk : σ'.comp (Kbar K F).val = (Kbar K F).val := AlgHom.ext fun c ↦
    ((hφ (algebraMap (Kbar K F) (coverGeomField f p n) c)).symm.trans
      (congrArg Subtype.val (φ.commutes c)))
  have hσσ : σ'.comp (σ.restrictScalars K).toAlgHom = AlgHom.id K (Ω F) := AlgHom.ext fun x ↦ by
    change σ⁻¹ (σ x) = x
    rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
  -- The generic point over `Kbar K F`, on `Spec Ω`.
  have hd : incl ≫ (ConstantExtension.tensorGenericPoint (k := Kbar K F)
      (L := coverGeomField f p n) (𝒞.ηC n)).left = baseChangePoint (Kbar K F).val ξ := by
    refine bc_ext ?_ ?_
    · rw [Category.assoc]
      refine (congrArg (incl ≫ ·) (ConstantExtension.tensorGenericPoint_left_fst (k := Kbar K F)
        (L := coverGeomField f p n) (𝒞.ηC n))).trans ?_
      simp only [baseChangePoint, pullback.lift_fst, ξ, Over.comp_left]
      rw [← Category.assoc, ← Spec.map_comp, AV.specMap_left]
      congr 2
      ext x
      exact (Standard.compositumTensorMap_tmul (Kbar K F) (coverEmb f p n) 1 x).trans
        (by rw [map_one, one_mul]; rfl)
    · rw [Category.assoc, Over.w]
      simp only [baseChangePoint]
      erw [pullback.lift_snd]
      change incl ≫ Spec.map (CommRingCat.ofHom
          (algebraMap (Kbar K F) (coverGeomField f p n))) =
        Spec.map (CommRingCat.ofHom (Kbar K F).val.toRingHom)
      rw [← Spec.map_comp]
      rfl
  -- `φ` is `σ⁻¹` on `Spec Ω`.
  have he : incl ≫ (SAV.specMap φ.toAlgHom).left = (SAV.specMap σ').left ≫ incl := by
    rw [AV.specMap_left, AV.specMap_left, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    ext z
    exact hφ z
  have : IsSeparated ((𝒞.C n).baseChange (Kbar K F)).hom := by
    change IsSeparated (pullback.snd (𝒞.C n).toOver.hom _)
    infer_instance
  have : IsDominant incl := by
    refine ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical
      (algebraMap (coverGeomField f p n) (Ω F))).mpr ?_⟩
    rw [(RingHom.injective_iff_ker_eq_bot _).mp (algebraMap (coverGeomField f p n) (Ω F)).injective]
    exact bot_le
  have : IsReduced (SAV.spec (Kbar K F) (coverGeomField f p n)).left :=
    inferInstanceAs (IsReduced (Spec (.of (coverGeomField f p n))))
  ext1
  refine ext_of_isDominant_of_isSeparated ((𝒞.C n).baseChange (Kbar K F)).hom
    ((Over.w _).trans (Over.w _).symm) incl ?_
  rw [Over.comp_left, Over.comp_left, reassoc_of% he, reassoc_of% hd, hd]
  change (SAV.specMap σ').left ≫ baseChangePoint (Kbar K F).val ξ ≫
    SmoothProjCurve.baseChangeProj (𝒞.C n).toOver ι.symm.toAlgHom ≫ g.hom.left ≫
      SmoothProjCurve.baseChangeProj (𝒞.C n).toOver ι.toAlgHom = _
  rw [SmoothProjCurve.baseChangePoint_comp_baseChangeProj_assoc, ← reassoc_of% hg,
    SmoothProjCurve.baseChangePoint_comp_baseChangeProj, AlgHom.comp_assoc, AlgEquiv.symm_comp,
    AlgHom.comp_id]
  refine bc_ext ?_ ?_
  · simp only [baseChangePoint, pullback.lift_fst, Over.comp_left, Category.assoc]
    rw [← Category.assoc, ← Over.comp_left, ← SAV.specMap_comp, hσσ, SAV.specMap_id, Over.id_left,
      Category.id_comp]
  · simp only [baseChangePoint, Category.assoc]
    erw [pullback.lift_snd, pullback.lift_snd]
    rw [← Over.comp_left, ← SAV.specMap_comp, hσk]

variable (hE : ∀ n, IsCurveFunctionField K (coverField f p n))

/-- **Deck transformations move the Abel–Jacobi values of the places of `K̄ · F_n`.** In the
setting of `CoverTower.specMap_tensorGenericPoint_baseChangeTransport`, `φ` moves the centre of a
place `R` of `K̄ · F_n` by `g` (`ConstantExtension.rationalPointOfSpec_tensorCentre_equiv`, i.e.
R. Hartshorne, *Algebraic geometry*, Chapter I, Corollary 6.12), so its Abel–Jacobi value moves by
`g_*`, up to the value `AJ(g c₀)` of the moved base point
(`SmoothProjCurve.AbelJacobiSystem.abelValue_pushforwardAt`). -/
theorem CoverTower.map_coverAbel_equivOfRingEquiv (n : ℕ) {σ : Gal(Ω F/F)}
    {g : Aut ((𝒞.C n).baseChange (AlgebraicClosure K))}
    (hg : baseChangePoint ((Kbar K F).val.comp ι.symm.toAlgHom)
        (SAV.specMap ((σ.restrictScalars K).toAlgHom) ≫
          SAV.specMap ((coverField f p n).val.restrictScalars K) ≫ 𝒞.ηC n) =
      baseChangePoint ((Kbar K F).val.comp ι.symm.toAlgHom)
          (SAV.specMap ((coverField f p n).val.restrictScalars K) ≫ 𝒞.ηC n) ≫ g.hom.left)
    (φ : coverGeomField f p n ≃ₐ[Kbar K F] coverGeomField f p n)
    (hφ : ∀ z, (φ z : Ω F) = σ⁻¹ z) {q : SAV.spec K (AlgebraicClosure K) ⟶ (𝒞.C n).toOver}
    (hq : (𝒞.C n).rationalPointOfSpec q = 𝒞.c₀ n ≫ g.hom)
    (R : TauCeti.Place (Kbar K F) (coverGeomField f p n)) :
    (ofTC (𝒞.𝒥 n).J).map ι.toAlgHom (coverAbel 𝒞 ι hE n
        (TauCeti.Place.equivOfRingEquiv (RingEquiv.refl _) φ.toRingEquiv (fun c ↦ φ.commutes c)
          R)) =
      AbelianVariety.endPointHom (𝒞.𝒥 n).J
          (TauCeti.AlgebraicGeometry.AbelianVariety.End.toHom
            ((𝒞.𝒥 n).autAction (AlgebraicClosure K) (𝒞.c₀ n) g))
          ((ofTC (𝒞.𝒥 n).J).map ι.toAlgHom (coverAbel 𝒞 ι hE n R)) +
        abelValue (ofTC (𝒞.𝒥 n).J) ((𝒞.𝒥 n).abelJacobi (AlgebraicClosure K) (𝒞.c₀ n))
          (AlgHom.id K _) q := by
  have hL := isFunctionField_coverGeomField (hE n)
  have : IsAlgClosed (Kbar K F) := IsAlgClosure.isAlgClosed K
  -- The base point `c₀ n` lies over its transport along `ι⁻¹`.
  have hy : (𝒞.c₀ n).left ≫ SmoothProjCurve.baseChangeProj (𝒞.C n).toOver ι.toAlgHom =
      Spec.map (CommRingCat.ofHom ι.toAlgHom.toRingHom) ≫
        (SmoothProjCurve.extendPoint ι.symm.toAlgHom (𝒞.c₀ n)).left := by
    have h := congrArg (Spec.map (CommRingCat.ofHom ι.toAlgHom.toRingHom) ≫ · ≫
      SmoothProjCurve.baseChangeProj (𝒞.C n).toOver ι.toAlgHom)
      (SmoothProjCurve.extendPoint_left_baseChangeProj ι.symm.toAlgHom (𝒞.c₀ n))
    simp only [Category.assoc, SmoothProjCurve.baseChangeProj_comp, AlgEquiv.symm_comp,
      SmoothProjCurve.baseChangeProj_id, Category.comp_id] at h
    rw [h, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
    change _ = Spec.map (CommRingCat.ofHom (ι.toAlgHom.comp ι.symm.toAlgHom).toRingHom) ≫ _
    rw [AlgEquiv.comp_symm]
    exact ((congrArg (· ≫ _) (Spec.map_id _)).trans (Category.id_comp _)).symm
  have hA (R : TauCeti.Place (Kbar K F) (coverGeomField f p n)) :
      (ofTC (𝒞.𝒥 n).J).map ι.toAlgHom (coverAbel 𝒞 ι hE n R) =
        abelValue (ofTC (𝒞.𝒥 n).J) ((𝒞.𝒥 n).abelJacobi (AlgebraicClosure K) (𝒞.c₀ n))
          (AlgHom.id K _) (SAV.specMap ι.toAlgHom ≫ ConstantExtension.tensorCentre (𝒞.ηC n) hL R) :=
    (𝒞.𝒥 n).map_abelValue_of_baseChangeProj ι.toAlgHom hy _
  have hgen := 𝒞.specMap_tensorGenericPoint_baseChangeTransport ι n hg φ hφ
  rw [hA, hA]
  refine (𝒞.𝒥 n).abelValue_pushforwardAt (𝒞.c₀ n) g.hom hq ?_
  have h2 := ConstantExtension.rationalPointOfSpec_tensorCentre_equiv (𝒞.ηC n) hL φ _ hgen R
  ext1
  rw [Over.comp_left, SmoothProjCurve.rationalPointOfSpec_specMap_left,
    SmoothProjCurve.rationalPointOfSpec_specMap_left, h2, Over.comp_left, Category.assoc,
    SmoothProjCurve.baseChangeTransport_left_comp]
  simp only [Category.assoc]

end Generic

end SectionConjecture
