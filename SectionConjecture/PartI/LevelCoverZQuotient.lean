import SectionConjecture.PartI.AbelPushforward
import SectionConjecture.PartI.LevelCoverDeck
import SectionConjecture.PartI.LevelCoverGalois

/-!
# `B_H` and the function field of `Z_n`

Steps of `CoverTower.exists_isFractionRing_zQuotient` (`LevelCoverPicard.lean`; draft §5,
splitglobal.tex l.174–183; splitlocal.tex l.52–60). Let `B_H = L_{Δ_H} ∩ K̄ · F_n` be the field of
the local level `H` (`levelCoverField`), `Z_n = C_n / A` the quotient of the local cover
(`SplitLocal.ZQuotient`), and `y_R ∈ C_{n,k}(k̄)` the centre of a place `R` of `K̄ · F_n`, read
along `ι_v : K̄ → k̄`.

* `SmoothProjCurve.extendPoint_curveTowerIso_inv_left_baseChangeProj`,
  `SmoothProjCurve.extendPoint_curveTowerIso_inv_baseChangeMap_left_baseChangeProj`: the point of
  `(Y_k)_Ω` over a point `q` of `Y` along `j ∘ ψ` lies over the point `ψ(q)` of `Y_k` along `j`,
  also after a map `Y_k → D`.
* `SmoothProjCurve.AbelJacobiSystem.symm_map_abelValue`: Abel–Jacobi values under an extension
  `E → Ω` of fields; `SmoothProjCurve.AbelJacobiSystem.ofMul_abelJacobi_translate`: changing the
  base point over `Ω`.
* `CoverTower.exists_zQuotient_coverAbel_eq_abelValue_add`: `g(ι(Σ R))` is the Abel–Jacobi value
  of `π_n φ(y_R)` on `J'_n`, up to a constant.
* `CoverTower.exists_isFractionRing_zQuotient_centre`: `Frac(k̄ ⊗_{K̄} B_H)` is the function field
  of `Z_{n,k̄}`, and the prolongation of `R|_{B_H}` has centre `π_n φ(y_R)`.
-/

noncomputable section

namespace SectionConjecture

open CategoryTheory AlgebraicGeometry TauCeti SplitLocal LocalCover Standard.GeometricTower
open scoped Semidirect TensorProduct

local notation "k̄" => AlgebraicClosure

/-! ### Points over a tower of fields -/

section Points

variable {K : Type} [Field K] {k : Type} [Field k] [Algebra K k] {M : Type} [Field M]
  [Algebra K M] {E : Type} [Field E] [Algebra k E] [Algebra K E] [IsScalarTower K k E]
  {Ω : Type} [Field Ω] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω]

/-- **A point of `(Y_k)_Ω` over a point of `Y`**: for `ψ : M → E` over `K` and `j : E → Ω` over
`k`, the point of `(Y_k)_Ω ≅ Y_Ω` given by `q ∈ Y(M)` along `j ∘ ψ` (`SmoothProjCurve.extendPoint`)
lies over the point `ψ(q)` of `Y_k(E)` (`pointOfScalarTower`) along `j`. Both sides are compared
in `Y` and over `Spec k`, and over `Spec E` (`bc_ext`). -/
theorem SmoothProjCurve.extendPoint_curveTowerIso_inv_left_baseChangeProj (Y : SmoothProjCurve K)
    (ψ : M →ₐ[K] E) (j : E →ₐ[k] Ω) (q : SAV.spec K M ⟶ Y.toOver) :
    (SmoothProjCurve.extendPoint ((j.restrictScalars K).comp ψ) (Y.rationalPointOfSpec q) ≫
        (SmoothProjCurve.curveTowerIso k Ω Y).inv).left ≫
      SmoothProjCurve.baseChangeProj (Y.baseChangeCurve k).toOver j =
    Spec.map (CommRingCat.ofHom j.toRingHom) ≫ ((Y.baseChangeCurve k).rationalPointOfSpec
      (pointOfScalarTower (E := k) (SAV.specMap ψ ≫ q))).left := by
  set e : M →ₐ[K] Ω := (j.restrictScalars K).comp ψ
  -- The point `x` of `(Y_k)_Ω`, read in `Y`.
  have hx : (SmoothProjCurve.extendPoint e (Y.rationalPointOfSpec q) ≫
      (SmoothProjCurve.curveTowerIso k Ω Y).inv).left ≫
        bcFst Ω (Y.baseChangeCurve k).toOver ≫ bcFst k Y.toOver =
      Spec.map (CommRingCat.ofHom e.toRingHom) ≫ q.left := by
    rw [Over.comp_left, Category.assoc, SmoothProjCurve.curveTowerIso, towerIso_inv_fst,
      ← baseChangeProj_bcFst Y.toOver e, ← Category.assoc,
      SmoothProjCurve.extendPoint_left_baseChangeProj, Category.assoc]
    change _ ≫ Limits.pullback.lift _ _ _ ≫ Limits.pullback.fst _ _ = _
    rw [Limits.pullback.lift_fst]
  -- The point `x` of `(Y_k)_Ω` lies over `Spec Ω → Spec k`.
  have hxk : (SmoothProjCurve.extendPoint e (Y.rationalPointOfSpec q) ≫
      (SmoothProjCurve.curveTowerIso k Ω Y).inv).left ≫
        bcFst Ω (Y.baseChangeCurve k).toOver ≫ ((baseChangeOver K k).obj Y.toOver).hom =
      Spec.map (CommRingCat.ofHom (algebraMap k Ω)) := by
    rw [bcFst_hom, ← Category.assoc, Over.w]
    exact Category.id_comp _
  apply bc_ext (L := E)
  · rw [Category.assoc, baseChangeProj_bcFst]
    change _ = Spec.map (CommRingCat.ofHom j.toRingHom) ≫ Limits.pullback.lift _ _ _ ≫
      Limits.pullback.fst _ _
    rw [Limits.pullback.lift_fst]
    apply bc_ext (L := k)
    · rw [Category.assoc, hx]
      change _ = Spec.map (CommRingCat.ofHom j.toRingHom) ≫ Limits.pullback.lift _ _ _ ≫
        Limits.pullback.fst _ _
      rw [Limits.pullback.lift_fst, Over.comp_left, AV.specMap_left, ← Spec.map_comp_assoc,
        ← CommRingCat.ofHom_comp]
      rfl
    · rw [Category.assoc, hxk, Category.assoc, Over.w]
      change _ = Spec.map _ ≫ Spec.map (CommRingCat.ofHom (algebraMap k E))
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 2
      exact (j.comp_algebraMap).symm
  · rw [Category.assoc, baseChangeProj_hom, ← Category.assoc, Over.w, Category.assoc, Over.w]
    exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- **`SmoothProjCurve.extendPoint_curveTowerIso_inv_left_baseChangeProj` after a map
`π : Y_k → D`**: the image under `π` of the point of `(Y_k)_Ω` given by `q ∈ Y(M)` along `j ∘ ψ`
lies over the point `π(ψ(q))` of `D(E)` along `j` (`SmoothProjCurve.baseChangeProj_naturality`,
`rationalPointOfSpec_comp_baseChangeMap`). -/
theorem SmoothProjCurve.extendPoint_curveTowerIso_inv_baseChangeMap_left_baseChangeProj
    (Y : SmoothProjCurve K) {D : SmoothProjCurve k} (π : (Y.baseChangeCurve k).toOver ⟶ D.toOver)
    (ψ : M →ₐ[K] E) (j : E →ₐ[k] Ω) (q : SAV.spec K M ⟶ Y.toOver) :
    ((SmoothProjCurve.extendPoint ((j.restrictScalars K).comp ψ) (Y.rationalPointOfSpec q) ≫
        (SmoothProjCurve.curveTowerIso k Ω Y).inv) ≫ SmoothProjCurve.baseChangeMap π Ω).left ≫
      SmoothProjCurve.baseChangeProj D.toOver j =
    Spec.map (CommRingCat.ofHom j.toRingHom) ≫ (D.rationalPointOfSpec
      (pointOfScalarTower (E := k) (SAV.specMap ψ ≫ q) ≫ π)).left := by
  rw [← rationalPointOfSpec_comp_baseChangeMap (Y := Y.baseChangeCurve k) π,
    Over.comp_left _ _ _ _ (SmoothProjCurve.baseChangeMap π Ω),
    Over.comp_left _ _ _ _ (SmoothProjCurve.baseChangeMap π E), Category.assoc,
    ← SmoothProjCurve.baseChangeProj_naturality, ← Category.assoc,
    SmoothProjCurve.extendPoint_curveTowerIso_inv_left_baseChangeProj, Category.assoc]

end Points

/-! ### Abel–Jacobi values over `Ω` -/

namespace SmoothProjCurve.AbelJacobiSystem

open scoped CategoryTheory.MonObj

variable {k : Type} [Field k] {E : Type} [Field E] [Algebra k E] {Ω : Type} [Field Ω]
  [Algebra k Ω]

/-- **Changing the base point of Abel–Jacobi values over `Ω`**: `AJ_b(x) = AJ_y(x) - AJ_y(b)`, by
`abelJacobi_translate`. -/
theorem ofMul_abelJacobi_translate {D : SmoothProjCurve k} (𝒥 : D.AbelJacobiSystem)
    (x b y : D.Point Ω) :
    Additive.ofMul (CartesianMonoidalCategory.toUnit (SAV.spec Ω Ω) ≫ x ≫ 𝒥.abelJacobi Ω b) =
      Additive.ofMul (CartesianMonoidalCategory.toUnit (SAV.spec Ω Ω) ≫ x ≫ 𝒥.abelJacobi Ω y) -
        Additive.ofMul (CartesianMonoidalCategory.toUnit (SAV.spec Ω Ω) ≫ b ≫
          𝒥.abelJacobi Ω y) := by
  rw [𝒥.abelJacobi_translate Ω y b, ← ofMul_div]
  apply congrArg Additive.ofMul
  simp only [GrpObj.comp_div, CartesianMonoidalCategory.comp_toUnit_assoc]

/-- **Abel–Jacobi values under an extension of fields**: for `j : E → Ω` over `k` and points `x`,
`y'` of `D_Ω` over the points `w`, `y` of `D(E)` along `j`, the image along `j` of
`AJ_y(w) ∈ J_D(E)`, read in `J_{D,Ω}(Ω)`, is the value at `x` of the Abel–Jacobi map of `D` over
`Ω` based at `y'`. Both are read in `J_D`, where they agree by `abelJacobi_baseChange`. -/
theorem symm_map_abelValue {D : SmoothProjCurve k} (𝒥 : D.AbelJacobiSystem) (j : E →ₐ[k] Ω)
    {y : D.Point E} {w : SAV.spec k E ⟶ D.toOver} {x y' : D.Point Ω}
    (hx : x.left ≫ baseChangeProj D.toOver j =
      Spec.map (CommRingCat.ofHom j.toRingHom) ≫ (D.rationalPointOfSpec w).left)
    (hy : y'.left ≫ baseChangeProj D.toOver j =
      Spec.map (CommRingCat.ofHom j.toRingHom) ≫ y.left) :
    (AV.baseChangePointEquiv (k := Ω) (ofTC 𝒥.J) Ω).symm ((ofTC 𝒥.J).map j
        (abelValue (ofTC 𝒥.J) (𝒥.abelJacobi E y) (AlgHom.id k E) w)) =
      Additive.ofMul (CartesianMonoidalCategory.toUnit (SAV.spec Ω Ω) ≫ x ≫
        𝒥.abelJacobi Ω y') := by
  refine (AddEquiv.symm_apply_eq _).mpr ?_
  apply Additive.toMul.injective
  apply Over.OverMorphism.ext
  refine Eq.trans ?_ (AV.baseChangePointEquiv_left (k := Ω) (ofTC 𝒥.J) Ω
    (Additive.ofMul (CartesianMonoidalCategory.toUnit (SAV.spec Ω Ω) ≫ x ≫
      𝒥.abelJacobi Ω y'))).symm
  have hK := 𝒥.abelJacobi_baseChange E Ω j y y' hy
  have hu : (CartesianMonoidalCategory.toUnit (SAV.spec Ω Ω)).left = 𝟙 _ := by
    simp [SAV.spec]
  change (SAV.specMap j).left ≫ baseChangePoint (AlgHom.id k E) w ≫
      (𝒥.abelJacobi E y).left ≫ baseChangeFst 𝒥.J E =
    ((CartesianMonoidalCategory.toUnit (SAV.spec Ω Ω)).left ≫ x.left ≫
      (𝒥.abelJacobi Ω y').left) ≫ baseChangeFst 𝒥.J Ω
  rw [Category.assoc, Category.assoc, ← hK, reassoc_of% hx, hu, Category.id_comp,
    rationalPointOfSpec_left, AV.specMap_left]

end SmoothProjCurve.AbelJacobiSystem

/-! ### `g(ι(Σ R))` as an Abel–Jacobi value on `Z_n` -/

section Local

variable {K F : Type} [Field K] [Field F] [Algebra K F] {f : GK K F → Pi1 K F} {p : ℕ}
  [Fact p.Prime] (𝒞 : CoverTower f p) {k : Type} [Field k] [Algebra K k] {Ω : Type} [Field Ω]
  [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω]

/-- **`g(ι(Σ R))` is the Abel–Jacobi value of `π_n φ(y_R)` on `J'_n`, up to a constant** (draft
§5, splitglobal.tex l.174–183; splitlocal.tex l.52–60). Let `g` be the composite of `ι_v ∘ ι⁻¹`,
`J_n(k̄) = J_{n,k}(k̄)` and the point maps of the Jacobian norms along `φ` and `π_n` (as in
`CoverTower.zQuotient_coverAbel_eq_of_deck`), and `y_R ∈ C_{n,k}(k̄)` the centre of a place `R` of
`K̄ · F_n` read along `ι_v` (`pointOfScalarTower`). For `y₀ ∈ Z_n(k̄)` there is `c₀` with
`g(ι(Σ R)) = AJ_{y₀}(π_n φ(y_R)) + c₀` for every `R`. After `j : k̄ → Ω`, `g(ι(Σ R))` is the
Abel–Jacobi value of `π_n φ(y_R)` over `Ω` based at `π_n φ(c₀ n)`
(`SmoothProjCurve.AbelJacobiSystem.symm_map_pointHom_pushforward_abelValue`,
`CoverTower.map_coverAbel_eq_abelValue`), and so is `AJ_{y₀}(π_n φ(y_R))` based at `y₀`
(`SmoothProjCurve.AbelJacobiSystem.symm_map_abelValue`); changing the base point translates
(`abelJacobi_translate`), so `c₀ = -AJ_{y₀}(π_n φ(c₀ n))`. -/
theorem CoverTower.exists_zQuotient_coverAbel_eq_abelValue_add [CharZero K] [CharZero k]
    (ι : Kbar K F ≃ₐ[K] k̄ K) (hE : ∀ n, IsCurveFunctionField K (coverField f p n))
    (ιv : Kbar K F →ₐ[K] k̄ k) (j : k̄ k →ₐ[k] Ω) {n : ℕ} [IsAlgClosed (Kbar K F)]
    [IsFractionRing (Kbar K F ⊗[K] coverField f p n) (coverGeomField f p n)]
    {z : (𝒞.X.baseChangeCurve k).Point k} {O : ValuationSubring k}
    {𝒢 : GoodModels (𝒞.𝒥X.baseChange k) z O} {V : ValuationSubring Ω}
    {hV : V.comap (algebraMap k Ω) = O} {b : ℕ}
    (qZ : ZQuotient (𝒞.𝒥X.baseChange k) z 𝒢 Ω hV p b n) (𝒥Z : qZ.curve.AbelJacobiSystem)
    {C : SmoothProjCurve k} (isoC : C.toOver ≅ cover (𝒞.𝒥X.baseChange k) z (p ^ n))
    (𝒥C : C.AbelJacobiSystem) (φ : ((𝒞.C n).baseChangeCurve k).toOver ≅ C.toOver)
    (y₀ : qZ.curve.Point (k̄ k)) :
    ∃ c₀ : (ofTC 𝒥Z.J).Point (k̄ k), ∀ R : TauCeti.Place (Kbar K F) (coverGeomField f p n),
      AbelianVariety.pointHom (𝒥C.pushforward 𝒥Z (isoC.hom ≫ qZ.π)) (k̄ k)
          (AbelianVariety.pointHom (((𝒞.𝒥 n).baseChange k).pushforward 𝒥C φ.hom) (k̄ k)
            (AV.toBaseChange (k := k) (L := k̄ k) (ofTC (𝒞.𝒥 n).J)
              ((ofTC (𝒞.𝒥 n).J).map (ιv.comp ι.symm.toAlgHom) ((ofTC (𝒞.𝒥 n).J).map
                ι.toAlgHom (coverAbel 𝒞 ι hE n R))))) =
        abelValue (ofTC 𝒥Z.J) (𝒥Z.abelJacobi (k̄ k) y₀) (AlgHom.id k (k̄ k))
            (pointOfScalarTower (E := k) (SAV.specMap ιv ≫ ConstantExtension.tensorCentre
              (𝒞.ηC n) (isFunctionField_coverGeomField (hE n)) R) ≫
                φ.hom ≫ isoC.hom ≫ qZ.π) + c₀ := by
  obtain ⟨q₀, hq₀⟩ := (𝒞.C n).exists_rationalPointOfSpec_eq (𝒞.c₀ n)
  -- `y₀` read over `Ω`.
  have hy₀ := SmoothProjCurve.extendPoint_left_baseChangeProj j y₀
  -- Points of `(C_{n,k})_Ω` over points of `C_n(K̄)`.
  have hover (q : SAV.spec K (k̄ K) ⟶ (𝒞.C n).toOver) :
      (SmoothProjCurve.extendPoint ((j.restrictScalars K).comp (ιv.comp ι.symm.toAlgHom))
          ((𝒞.C n).rationalPointOfSpec q) ≫
            (SmoothProjCurve.curveTowerIso k Ω (𝒞.C n)).inv).left ≫
        (SmoothProjCurve.curveTowerIso k Ω (𝒞.C n)).hom.left ≫
          SmoothProjCurve.baseChangeProj (𝒞.C n).toOver
            ((j.restrictScalars K).comp (ιv.comp ι.symm.toAlgHom)) =
        Spec.map (CommRingCat.ofHom
          ((j.restrictScalars K).comp (ιv.comp ι.symm.toAlgHom)).toRingHom) ≫
            ((𝒞.C n).rationalPointOfSpec q).left := by
    rw [Over.comp_left, Category.assoc, ← Category.assoc
      (SmoothProjCurve.curveTowerIso k Ω (𝒞.C n)).inv.left, ← Over.comp_left, Iso.inv_hom_id,
      Over.id_left, Category.id_comp]
    exact SmoothProjCurve.extendPoint_left_baseChangeProj _ _
  -- The base point `c₀ n`, read over `Ω` and on `Z_n`.
  have hb := hover q₀
  rw [hq₀] at hb
  have hxb := SmoothProjCurve.extendPoint_curveTowerIso_inv_baseChangeMap_left_baseChangeProj
    (𝒞.C n) (φ.hom ≫ isoC.hom ≫ qZ.π) (ιv.comp ι.symm.toAlgHom) j q₀
  rw [hq₀] at hxb
  refine ⟨-abelValue (ofTC 𝒥Z.J) (𝒥Z.abelJacobi (k̄ k) y₀) (AlgHom.id k (k̄ k))
    (pointOfScalarTower (E := k) (SAV.specMap (ιv.comp ι.symm.toAlgHom) ≫ q₀) ≫
      φ.hom ≫ isoC.hom ≫ qZ.π), fun R ↦ ?_⟩
  -- The centre of `R`, read over `Ω` and on `Z_n`.
  have hψw : SAV.specMap (ιv.comp ι.symm.toAlgHom) ≫ SAV.specMap ι.toAlgHom ≫
      ConstantExtension.tensorCentre (𝒞.ηC n) (isFunctionField_coverGeomField (hE n)) R =
      SAV.specMap ιv ≫
        ConstantExtension.tensorCentre (𝒞.ηC n) (isFunctionField_coverGeomField (hE n)) R := by
    rw [← Category.assoc, ← SAV.specMap_comp]
    congr 2
    ext x
    simp
  have hxR := SmoothProjCurve.extendPoint_curveTowerIso_inv_baseChangeMap_left_baseChangeProj
    (𝒞.C n) (φ.hom ≫ isoC.hom ≫ qZ.π) (ιv.comp ι.symm.toAlgHom) j (SAV.specMap ι.toAlgHom ≫
      ConstantExtension.tensorCentre (𝒞.ηC n) (isFunctionField_coverGeomField (hE n)) R)
  rw [hψw] at hxR
  have hL := SmoothProjCurve.AbelJacobiSystem.symm_map_pointHom_pushforward_abelValue (𝒞.𝒥 n)
    𝒥C 𝒥Z φ.hom (isoC.hom ≫ qZ.π) (ιv.comp ι.symm.toAlgHom) j (hover (SAV.specMap ι.toAlgHom ≫
      ConstantExtension.tensorCentre (𝒞.ηC n) (isFunctionField_coverGeomField (hE n)) R)) hb
  rw [← 𝒞.map_coverAbel_eq_abelValue ι hE n R] at hL
  -- Compare both sides after `j`, as Abel–Jacobi values over `Ω`.
  apply PointKummer.map_injective (ofTC 𝒥Z.J) j (RingHom.injective j.toRingHom)
  apply (AV.baseChangePointEquiv (k := Ω) (ofTC 𝒥Z.J) Ω).symm.injective
  refine hL.trans ?_
  rw [map_add, map_add, map_neg, map_neg,
    SmoothProjCurve.AbelJacobiSystem.symm_map_abelValue 𝒥Z j hxR hy₀,
    SmoothProjCurve.AbelJacobiSystem.symm_map_abelValue 𝒥Z j hxb hy₀,
    SmoothProjCurve.AbelJacobiSystem.ofMul_abelJacobi_translate 𝒥Z _ _
      (SmoothProjCurve.extendPoint j y₀)]
  exact sub_eq_add_neg _ _

end Local

/-! ### The function field of `Z_{n,k̄}` -/

section Geometry

variable {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero K] [CharZero F]
  {f : GK K F → Pi1 K F} {p : ℕ} [Fact p.Prime] (𝒞 : CoverTower f p)
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ρ : G →* ContinuousOut (GeomProP K F p)} (s : AbelianSplitting ρ)

-- The statement keeps `hg`, `[CharZero F]` and `[IsTopologicalGroup G]`, although the proof does
-- not use them.
set_option linter.unusedSectionVars false in
set_option linter.unusedVariables false in
set_option maxHeartbeats 400000 in
/-- **`Frac(k̄ ⊗_{K̄} B_H)` is the function field of `Z_{n,k̄}`, compatibly with centres** (draft
§5, splitglobal.tex l.174–183; splitlocal.tex l.52–60). In the setting of
`CoverTower.exists_isFractionRing_zQuotient`, `L_Z = Frac(k̄ ⊗_k E_Z)` is also the fraction field
of `k̄ ⊗_{K̄} B_H`, for an algebra map over `k̄`, such that for every place `R` of `K̄ · F_n` the
prolongation `Q` of `R|_{B_H}` to `L_Z` (`ConstantExtension.IsConstantPlace`) has centre
`π_n φ(y_R)` on `Z_n`, where `y_R ∈ C_{n,k}(k̄)` is the centre of `R` read along `ι_v`
(`pointOfScalarTower`).

Proof sketch. `Gal(K̄ · F_n / B_H)` consists of the restrictions of the elements of `Gal(Ω/F)`
over `Δ_H` (`exists_mem_geomPreimage_of_restrict_eq`), which act on `C_{n,K̄}` as the deck
transformations `τ_n(θ_n t)` for `t` in the image `p^b L + p^n T` of `Δ_H`
(`CoverTower.IsDeckLevel`, `mem_bnSubgroup_of_map_mem`). By `hLθ`, `θ` maps `p^b L + p^n T` onto
`p^b L' + p^n T`, so over `k̄` they act on `C_{n,k̄}` as the whole group `A` of translations with
`Z_n = C_n / A` (`CoverTower.deck_baseChange_comp_eq_translateT`, `CoverQuotient.descΩ`). Inside
`k̄(C_n) = Frac(k̄ ⊗_{K̄} (K̄ · F_n))`, `Frac(k̄ ⊗_{K̄} B_H)` is the field of invariants of
`Gal(K̄ · F_n / B_H)` acting on the second factor (Artin's theorem), and `k̄(Z_n)` is the field of
`A`-invariants (the quotient of a curve by a finite group: D. Mumford, *Abelian varieties*, §7,
Theorem 1); so the two agree. The prolongation of `R` to `k̄(C_n)` has centre `y_R`, and centres of
places correspond under the dominant map `π_n ∘ φ : C_{n,k̄} → Z_{n,k̄}`.

Proof: from `LocalCover.CoverQuotient.exists_mem_range_iff`,
`CoverTower.specMap_tensorFractionAut_comp_eq_translateT`, `CoverTower.forall_torsion_fixed_iff`,
`exists_isFractionRing_of_range_eq` and `tensorCentre_eq_pointOfScalarTower_comp`. -/
theorem CoverTower.exists_isFractionRing_zQuotient_centre (hF : IsCurveFunctionField K F)
    (hg : 2 ≤ genus K F) (hcont : Continuous f) (hres : ∀ g, pi1Res K F (f g) = g)
    (hab : ∀ g h n, f (g * h) * (f g * f h)⁻¹ ∈ abelianLevel K F p n)
    (ι : Kbar K F ≃ₐ[K] k̄ K) (hE : ∀ n, IsCurveFunctionField K (coverField f p n))
    {θT : Additive (TopologicalAbelianization (GeomProP K F p)) ≃+ 𝒞.T}
    {θ : ∀ n : ℕ, TLevel (GeomProP K F p) (p ^ n) ≃* 𝒞.Deck n}
    (hθT : ∀ (n : ℕ) (t : TopologicalAbelianization (GeomProP K F p)),
      θ n (t : TLevel (GeomProP K F p) (p ^ n)) =
        Multiplicative.ofAdd (TateModule.proj n (θT (Additive.ofMul t))))
    (hθ : ∀ n, 𝒞.IsDeckLevel ι n (θ n)) {k : Type} [Field k] [CharZero k] [Algebra K k]
    (ιv : Kbar K F →ₐ[K] k̄ k) (ιG : Field.absoluteGaloisGroup k →* G) (hιc : Continuous ιG)
    {z : (𝒞.X.baseChangeCurve k).Point k} {O : ValuationSubring k}
    (𝒢 : GoodModels (𝒞.𝒥X.baseChange k) z O) {Ωv : Type} [Field Ωv] [IsAlgClosed Ωv]
    [Algebra k Ωv] {V : ValuationSubring Ωv} (hV : V.comap (algebraMap k Ωv) = O)
    (j : k̄ k →ₐ[k] Ωv) {L : Subgroup (TopologicalAbelianization (GeomProP K F p))}
    (hLθ : ∀ t, t ∈ L ↔
      ((Standard.tateMapEquiv ((ofTC 𝒞.𝒥X.J).baseChange k) p j
        (Standard.tateCongr p (AV.baseChangePointEquiv (k := k) (ofTC 𝒞.𝒥X.J) (k̄ k)).symm
          (Standard.tateMapEquiv (ofTC 𝒞.𝒥X.J) p (ιv.comp ι.symm.toAlgHom)
            (θT (Additive.ofMul t))))) : tate (𝒞.𝒥X.baseChange k) Ωv p) ∈
        connected (𝒞.𝒥X.baseChange k) z 𝒢 hV p)
    (hL : IsImageStable (ρ.comp ιG) L) (b n : ℕ)
    (qZ : ZQuotient (𝒞.𝒥X.baseChange k) z 𝒢 Ωv hV p b n) {C : SmoothProjCurve k}
    (isoC : C.toOver ≅ cover (𝒞.𝒥X.baseChange k) z (p ^ n))
    (φ : ((𝒞.C n).baseChangeCurve k).toOver ≅ C.toOver)
    (hφ : φ.hom ≫ isoC.hom ≫ toCurve (𝒞.𝒥X.baseChange k) z (p ^ n) ≫
      (curveSelfIso (X := 𝒞.X.baseChangeCurve k)).hom = (baseChangeOver K k).map (𝒞.π n))
    {EZ : Type} [Field EZ] [Algebra k EZ] (ηZ : SAV.spec k EZ ⟶ qZ.curve.toOver)
    (hflat : Flat ηZ.left) (hmono : Mono ηZ.left) {LZ : Type} [Field LZ] [Algebra (k̄ k) LZ]
    [Algebra (k̄ k ⊗[k] EZ) LZ] [IsScalarTower (k̄ k) (k̄ k ⊗[k] EZ) LZ]
    [IsFractionRing (k̄ k ⊗[k] EZ) LZ] (hLZ : TauCeti.IsFunctionField (k̄ k) LZ)
    [Algebra (Kbar K F) (k̄ k)] (hιv : ∀ x, algebraMap (Kbar K F) (k̄ k) x = ιv x)
    [IsAlgClosed (Kbar K F)]
    [IsFractionRing (Kbar K F ⊗[K] coverField f p n) (coverGeomField f p n)] :
    ∃ (_ : Algebra (k̄ k ⊗[Kbar K F]
        levelCoverField f p n (geomStab (s.comap ιG hιc) (localLevel (ρ.comp ιG) p hL b n))) LZ),
      IsScalarTower (k̄ k) (k̄ k ⊗[Kbar K F]
        levelCoverField f p n (geomStab (s.comap ιG hιc) (localLevel (ρ.comp ιG) p hL b n))) LZ ∧
      IsFractionRing (k̄ k ⊗[Kbar K F]
        levelCoverField f p n (geomStab (s.comap ιG hιc) (localLevel (ρ.comp ιG) p hL b n))) LZ ∧
      ∀ (R : TauCeti.Place (Kbar K F) (coverGeomField f p n)) (Q : TauCeti.Place (k̄ k) LZ),
        ConstantExtension.IsConstantPlace (R.restrict (Kbar K F)
          (levelCoverField f p n (geomStab (s.comap ιG hιc) (localLevel (ρ.comp ιG) p hL b n))))
          Q →
        ConstantExtension.tensorCentre ηZ hLZ Q =
          pointOfScalarTower (E := k) (SAV.specMap ιv ≫ ConstantExtension.tensorCentre (𝒞.ηC n)
            (isFunctionField_coverGeomField (hE n)) R) ≫ φ.hom ≫ isoC.hom ≫ qZ.π := by
  classical
  set U := geomStab (s.comap ιG hιc) (localLevel (ρ.comp ιG) p hL b n)
  -- `ι_v` is the algebra map `K̄ → k̄`.
  have : IsScalarTower K (Kbar K F) (k̄ k) :=
    IsScalarTower.of_algebraMap_eq fun c ↦ by rw [hιv, ιv.commutes]
  have hιv' : IsScalarTower.toAlgHom K (Kbar K F) (k̄ k) = ιv := AlgHom.ext hιv
  subst hιv'
  -- The function field `M = Frac(k̄ ⊗_{K̄} K̄ · F_n)` of `C_{n,k̄}`.
  have hflatE := ConstantExtension.tensorGenericPoint_flat (k := Kbar K F)
    (L := coverGeomField f p n) (𝒞.ηC n) (𝒞.flat_ηC n)
  have hmonoE := ConstantExtension.tensorGenericPoint_mono (k := Kbar K F)
    (L := coverGeomField f p n) (𝒞.ηC n) (𝒞.mono_ηC n)
  obtain ⟨M, _, _, _, _, _, hM⟩ :=
    ((𝒞.C n).baseChangeCurve (Kbar K F)).exists_isFunctionField_tensor _ hflatE hmonoE (k̄ k)
  -- The generic point of `C_{n,k̄}`, read on the local cover through `φ`.
  let ηC := ConstantExtension.tensorGenericPoint (k := k̄ k) (L := M)
      (ConstantExtension.tensorGenericPoint (k := Kbar K F) (L := coverGeomField f p n)
        (𝒞.ηC n)) ≫
    (towerIso (Kbar K F) (k̄ k) (𝒞.C n).toOver).hom ≫ (towerIso k (k̄ k) (𝒞.C n).toOver).inv ≫
      (baseChangeOver k (k̄ k)).map (φ.hom ≫ isoC.hom)
  have hflatM := ConstantExtension.tensorGenericPoint_flat (k := k̄ k) (L := M) _ hflatE
  have hmonoM := ConstantExtension.tensorGenericPoint_mono (k := k̄ k) (L := M) _ hmonoE
  have : Flat ηC.left := by
    have : IsIso (towerIso (Kbar K F) (k̄ k) (𝒞.C n).toOver).hom.left :=
      (Over.forget _).map_isIso (towerIso (Kbar K F) (k̄ k) (𝒞.C n).toOver).hom
    have : IsIso (towerIso k (k̄ k) (𝒞.C n).toOver).inv.left :=
      (Over.forget _).map_isIso (towerIso k (k̄ k) (𝒞.C n).toOver).inv
    have : IsIso ((baseChangeOver k (k̄ k)).map (φ.hom ≫ isoC.hom)).left :=
      (Over.forget _).map_isIso ((baseChangeOver k (k̄ k)).map (φ.hom ≫ isoC.hom))
    simp only [ηC, Over.comp_left]
    infer_instance
  have : Mono ηC.left := by
    simp only [ηC, Over.comp_left]
    infer_instance
  have : Flat (ConstantExtension.tensorGenericPoint (k := k̄ k) (L := LZ) ηZ).left :=
    ConstantExtension.tensorGenericPoint_flat ηZ hflat
  have : Mono (ConstantExtension.tensorGenericPoint (k := k̄ k) (L := LZ) ηZ).left :=
    ConstantExtension.tensorGenericPoint_mono ηZ hmono
  -- `k̄(Z_n) ⊆ k̄(C_n)` is the field of invariants of the translations by `A`.
  obtain ⟨β, T, hβπ, hT, hfin, hrange⟩ := LocalCover.CoverQuotient.exists_mem_range_iff qZ
    (pow_pos (Fact.out : p.Prime).pos n) j ηC
    (ConstantExtension.tensorGenericPoint (k := k̄ k) (L := LZ) ηZ)
  -- The translations by the images of the elements over `Δ`.
  let Λ' : Additive (TopologicalAbelianization (GeomProP K F p)) ≃+
      tate (𝒞.𝒥X.baseChange k) (k̄ k) p :=
    θT.trans ((Standard.tateMapEquiv (ofTC 𝒞.𝒥X.J) p
      ((IsScalarTower.toAlgHom K (Kbar K F) (k̄ k)).comp ι.symm.toAlgHom)).toAddEquiv.trans
        (Standard.tateCongr p
          (AV.baseChangePointEquiv (k := k) (ofTC 𝒞.𝒥X.J) (k̄ k)).symm).toAddEquiv)
  have hcoe (t : TopologicalAbelianization (GeomProP K F p)) :
      ((TateModule.proj n (Λ' (Additive.ofMul t)) :
        TateModuleLevel p ((ofTC (𝒞.𝒥X.baseChange k).J).Point (k̄ k)) n) :
          (ofTC (𝒞.𝒥X.baseChange k).J).Point (k̄ k)) =
        AV.toBaseChange (k := k) (ofTC 𝒞.𝒥X.J) ((ofTC 𝒞.𝒥X.J).map
          ((IsScalarTower.toAlgHom K (Kbar K F) (k̄ k)).comp ι.symm.toAlgHom)
          ((Multiplicative.toAdd (θ n (t : TLevel (GeomProP K F p) (p ^ n))) :
            TateModuleLevel p ((ofTC 𝒞.𝒥X.J).Point (k̄ K)) n) :
              (ofTC 𝒞.𝒥X.J).Point (k̄ K))) := by
    rw [hθT, toAdd_ofAdd]
    have h := (AddEquiv.symm_apply_eq (AV.baseChangePointEquiv (k := k) (ofTC 𝒞.𝒥X.J) (k̄ k))).mpr
      (AV.baseChangePointEquiv_toBaseChange (k := k) (ofTC 𝒞.𝒥X.J)
        ((ofTC 𝒞.𝒥X.J).map ((IsScalarTower.toAlgHom K (Kbar K F) (k̄ k)).comp ι.symm.toAlgHom)
          (TateModule.proj n (θT (Additive.ofMul t)) : (ofTC 𝒞.𝒥X.J).Point (k̄ K)))).symm
    change (AV.baseChangePointEquiv (k := k) (ofTC 𝒞.𝒥X.J) (k̄ k)).symm
      ((ofTC 𝒞.𝒥X.J).map ((IsScalarTower.toAlgHom K (Kbar K F) (k̄ k)).comp ι.symm.toAlgHom)
        (TateModule.proj n (θT (Additive.ofMul t)) : (ofTC 𝒞.𝒥X.J).Point (k̄ K))) = _
    exact h
  have hTσ (σ : (res K F).ker) (δ : coverGeomField f p n ≃ₐ[Kbar K F] coverGeomField f p n)
      (hδ : ∀ z, (δ z : Ω F) = (σ : Gal(Ω F/F)) z) :
      T (TateModule.proj n (Λ' (Additive.ofMul (project K F p σ : GeomTate K F p)))) =
        tensorFractionAut (k̄ k) M δ := by
    have h₁ := 𝒞.specMap_tensorFractionAut_comp_eq_translateT ι (Ω' := k̄ k) n (hθ n)
      (φ.hom ≫ isoC.hom) (by rw [Category.assoc]; exact hφ) (M := M) σ δ hδ _ (hcoe _)
    have h₂ := hT (TateModule.proj n (Λ' (Additive.ofMul (project K F p σ : GeomTate K F p))))
    exact AlgEquiv.coe_toAlgHom_injective (algHom_eq_of_specMap_comp_eq ηC (h₂.trans h₁.symm))
  -- So `β(k̄(Z_n))` is the field of invariants of `Gal(K̄ · F_n / B_H)`.
  have hβ (x : M) := (hrange x).trans (𝒞.forall_torsion_fixed_iff s hF hcont hres
    (fun g h ↦ hab g h n) (hE n) ιG hιc 𝒢 hV j Λ' hLθ hL b T hTσ x)
  have := finiteDimensional_levelCoverField (U := U) (hE n)
  have := isGalois_levelCoverField hF hcont hres (fun g h ↦ hab g h n) (hE n) U
  obtain ⟨alg, hsc, hfr, hcomp⟩ := exists_isFractionRing_of_range_eq β hβ
  refine ⟨alg, hsc, hfr, fun R Q hQ ↦ ?_⟩
  -- The prolongation `Q'` of `R` to `M`; `Q` is its restriction along `β`.
  obtain ⟨Q', hQ'⟩ := ConstantExtension.exists_isConstantPlace hM R
    (R.degree_eq_one_of_isAlgClosed_of_isFunctionField (isFunctionField_coverGeomField (hE n)))
  let : Algebra LZ M := β.toRingHom.toAlgebra
  have : IsScalarTower (k̄ k) LZ M := IsScalarTower.of_algebraMap_eq fun c ↦ (β.commutes c).symm
  have : Module.Finite LZ M := hfin
  have hQ'' : ConstantExtension.IsConstantPlace (R.restrict (Kbar K F) (levelCoverField f p n U))
      (Q'.restrict (k̄ k) LZ) := by
    intro x
    rw [TauCeti.Place.mem_integers_restrict_iff, TauCeti.Place.mem_integers_restrict_iff,
      ← hQ' (algebraMap _ _ x)]
    change β (algebraMap _ LZ ((1 : k̄ k) ⊗ₜ[Kbar K F] x)) ∈ Q'.integers ↔ _
    rw [hcomp, Algebra.TensorProduct.map_tmul]
    rfl
  have hQeq := ConstantExtension.IsConstantPlace.eq
    (TauCeti.Place.degree_eq_one_of_isAlgClosed_of_isFunctionField
      (R.restrict (Kbar K F) (levelCoverField f p n U))
      (isFunctionField_levelCoverField (U := U) (hE n))) hQ hQ''
  -- The centres, by the valuative criteria.
  refine tensorCentre_eq_pointOfScalarTower_comp (𝒞.ηC n) (isFunctionField_coverGeomField (hE n))
    hM ηZ hLZ (φ.hom ≫ isoC.hom ≫ qZ.π) β ?_ hQ' fun y ↦ ?_
  · rw [← hβπ]
    simp only [ηC, Category.assoc, Functor.map_comp]
  · rw [hQeq, TauCeti.Place.mem_integers_restrict_iff]
    rfl

end Geometry

end SectionConjecture
