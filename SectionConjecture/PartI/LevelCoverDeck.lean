import SectionConjecture.PartI.DeckCentre
import SectionConjecture.PartI.KummerDeckLocal
import SectionConjecture.PartI.KummerPushPull
import SectionConjecture.PartI.KummerTranslation
import SectionConjecture.PartI.PointKummer
import SectionConjecture.PartI.SplitLocal
import SectionConjecture.Standard.GoodReductionValuations
import TauCeti.FieldTheory.FunctionField.Place.Extension.Galois

/-!
# The deck transformations of `K̄ · F_n` over `B_H`, read on `Z_n`

Ingredients of `CoverTower.zQuotientHom_coverAbel_eq_of_restrict_eq` (`KummerGraphNorm.lean`;
draft §5, splitglobal.tex l.174–183; splitlocal.tex l.52–60). Let `U ⊆ Δ` be a subgroup and
`B_U = L_U ∩ K̄ · F_n` (`levelCoverField`).

* `exists_mem_geomPreimage_of_restrict_eq`: `K̄ · F_n` is Galois over `B_U`, and its automorphisms
  over `B_U` are the restrictions of the elements of `Gal(Ω/F)` over `U`, by Artin's theorem. So
  two places of `K̄ · F_n` over the same place of `B_U` differ by such a restriction.
* `CoverTower.exists_mem_rationalPointOfSpec_tensorCentre_eq`: their centres on `C_{n,K̄}` differ
  by a deck transformation `τ_n(θ_n d)` with `d ∈ U` (`CoverTower.IsDeckLevel`).
* `CoverTower.deck_comp_baseChangeMap_eq`: for `t ∈ p^b L + p^n T`, the deck transformation
  `τ_n(θ_n t)`, read over `Ω` along `j ∘ ι_K`, leaves `π_n ∘ φ` invariant, as it becomes a
  translation by an element of the group `A` with `Z_n = C_n / A`.
* `SmoothProjCurve.AbelJacobiSystem.symm_toBaseChange_map_abelValue` and
  `SmoothProjCurve.AbelJacobiSystem.symm_map_pointHom_pushforward_abelValue`: Abel–Jacobi values
  under the base change from `K̄` to `Ω`, and `g(AJ_{c₀}(y)) = AJ_{π(c₀)}(π(y))` for the composite
  `g` of the Jacobian norms along `π = π₂ ∘ π₁`.
* `CoverTower.map_coverAbel_eq_abelValue`: `ι(Σ R)` is the Abel–Jacobi value of the centre of `R`.
* `CoverTower.zQuotient_coverAbel_eq_of_deck`: so `g ∘ ι ∘ Σ` takes the same value at two
  places whose centres differ by a deck transformation under which `π_n ∘ φ` is invariant.
-/

noncomputable section

namespace SectionConjecture

open CategoryTheory AlgebraicGeometry TauCeti SplitLocal LocalCover Standard.GeometricTower
open scoped Semidirect TensorProduct

local notation "k̄" => AlgebraicClosure

/-! ### `K̄ · F_n` over `B_U` -/

section Galois

variable {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero K] {p : ℕ} [Fact p.Prime]
  (hF : IsCurveFunctionField K F) {f : GK K F → Pi1 K F} (hcont : Continuous f)
  (hres : ∀ g, pi1Res K F (f g) = g) {n : ℕ}
  (hab : ∀ g h, f (g * h) * (f g * f h)⁻¹ ∈ abelianLevel K F p n)
  (hE : IsCurveFunctionField K (coverField f p n)) (U : Subgroup (GeomProP K F p))

include hF hcont hres hab hE in
/-- **Places of `K̄ · F_n` over the same place of `B_U` differ by an element over `U`** (draft §5,
splitglobal.tex l.174–183). The elements `σ` of `Gal(Ω/F)` over `U` (`geomPreimage`) fix
`B_U = L_U ∩ K̄ · F_n` and map `K̄ · F_n` to itself (`exists_algEquiv_coverGeomField`); the fixed
field of their restrictions is `B_U`, so by Artin's theorem (`IntermediateField.
fixingSubgroup_fixedField`) `K̄ · F_n / B_U` is Galois with group these restrictions. The Galois
group acts transitively on the places over a place of `B_U`
(`TauCeti.Place.exists_smul_eq_of_restrict_eq`; H. Stichtenoth, *Algebraic function fields and
codes*, Theorem 3.7.1). -/
theorem exists_mem_geomPreimage_of_restrict_eq
    {R R' : TauCeti.Place (Kbar K F) (coverGeomField f p n)}
    (hR : R.restrict (Kbar K F) (levelCoverField f p n U) =
      R'.restrict (Kbar K F) (levelCoverField f p n U)) :
    ∃ σ ∈ geomPreimage K F p U, ∃ δ : coverGeomField f p n ≃ₐ[Kbar K F] coverGeomField f p n,
      (∀ z, (δ z : Ω F) = σ z) ∧ R' = R.map δ := by
  classical
  have := finiteDimensional_levelCoverField (U := U) hE
  -- The restriction to `K̄ · F_n` of an element over `U` fixes `B_U`.
  have hrestr (σ : Gal(Ω F/F)) (hσ : σ ∈ geomPreimage K F p U) :
      ∃ δ : coverGeomField f p n ≃ₐ[levelCoverField f p n U] coverGeomField f p n,
        ∀ z, (δ z : Ω F) = σ z := by
    obtain ⟨φ, hφ⟩ := exists_algEquiv_coverGeomField hF hcont hres hab
      (geomPreimage_le_ker_res U hσ)
    refine ⟨{ φ.toRingEquiv with commutes' := fun b ↦ Subtype.ext ?_ }, hφ⟩
    have hb : (b : Ω F) ∈ levelField U := (IntermediateField.mem_inf.mp b.2).1
    exact (hφ _).trans ((IntermediateField.mem_fixedField_iff _ _).mp hb σ hσ)
  let S : Subgroup (coverGeomField f p n ≃ₐ[levelCoverField f p n U] coverGeomField f p n) :=
    { carrier := {δ | ∃ σ ∈ geomPreimage K F p U, ∀ z, (δ z : Ω F) = σ z}
      mul_mem' := by
        rintro δ₁ δ₂ ⟨σ₁, hσ₁, h₁⟩ ⟨σ₂, hσ₂, h₂⟩
        exact ⟨σ₁ * σ₂, mul_mem hσ₁ hσ₂, fun z ↦ by
          rw [AlgEquiv.mul_apply, h₁, h₂, AlgEquiv.mul_apply]⟩
      one_mem' := ⟨1, one_mem _, fun _ ↦ rfl⟩
      inv_mem' := by
        rintro δ ⟨σ, hσ, h⟩
        refine ⟨σ⁻¹, inv_mem hσ, fun z ↦ ?_⟩
        have h' := h (δ⁻¹ z)
        rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply] at h'
        rw [h', ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply] }
  -- The fixed field of the restrictions is `B_U`.
  have hS : IntermediateField.fixedField S = ⊥ := by
    refine eq_bot_iff.mpr fun x hx ↦ IntermediateField.mem_bot.mpr ?_
    have hxL : (x : Ω F) ∈ levelField U := by
      refine (IntermediateField.mem_fixedField_iff _ _).mpr fun σ hσ ↦ ?_
      obtain ⟨δ, hδ⟩ := hrestr σ hσ
      rw [← hδ]
      exact congrArg Subtype.val
        ((IntermediateField.mem_fixedField_iff _ _).mp hx δ ⟨σ, hσ, hδ⟩)
    exact ⟨⟨x, IntermediateField.mem_inf.mpr ⟨hxL, x.2⟩⟩, rfl⟩
  have : IsGalois (levelCoverField f p n U) (coverGeomField f p n) :=
    IsGalois.of_fixedField_eq_bot _ _
      (eq_bot_iff.mpr ((IntermediateField.fixedField_le le_top).trans hS.le))
  obtain ⟨δ, hδ⟩ := TauCeti.Place.exists_smul_eq_of_restrict_eq hR
  have hδS : δ ∈ S := by
    have h := IntermediateField.fixingSubgroup_fixedField S
    rw [hS, IntermediateField.fixingSubgroup_bot] at h
    exact h ▸ Subgroup.mem_top δ
  obtain ⟨σ, hσ, hσδ⟩ := hδS
  exact ⟨σ, hσ, δ.restrictScalars (Kbar K F), hσδ, hδ.symm⟩

end Galois

/-! ### Centres of places over the same place of `B_U` -/

section Centre

variable {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero K] {f : GK K F → Pi1 K F}
  {p : ℕ} [Fact p.Prime] (𝒞 : CoverTower f p)

/-- **Places over the same place of `B_U` have centres related by a deck transformation** (draft
§5, splitglobal.tex l.141–151, "compatible with the deck action up to inversion", and
l.174–183). If `R`, `R'` lie over the same place of `B_U`, then `R' = δ R` for the restriction
`δ` of some `σ` over `U` (`exists_mem_geomPreimage_of_restrict_eq`), and `σ⁻¹` moves the generic
point of `C_{n,K̄}` by the deck transformation `τ_n(θ_n d)`, `d` the image of `σ⁻¹` in `Δ`
(`CoverTower.IsDeckLevel`). So the centre of `R'` on `C_n(K̄)` is the image of that of `R` under
`τ_n(θ_n d)` (`ConstantExtension.rationalPointOfSpec_tensorCentre_equiv`), with `d ∈ U`. -/
theorem CoverTower.exists_mem_rationalPointOfSpec_tensorCentre_eq (hF : IsCurveFunctionField K F)
    (hcont : Continuous f) (hres : ∀ g, pi1Res K F (f g) = g) {n : ℕ}
    (hab : ∀ g h, f (g * h) * (f g * f h)⁻¹ ∈ abelianLevel K F p n) (ι : Kbar K F ≃ₐ[K] k̄ K)
    (hE : IsCurveFunctionField K (coverField f p n)) [IsAlgClosed (Kbar K F)]
    [IsFractionRing (Kbar K F ⊗[K] coverField f p n) (coverGeomField f p n)]
    {θ : TLevel (GeomProP K F p) (p ^ n) ≃* 𝒞.Deck n} (hθ : 𝒞.IsDeckLevel ι n θ)
    (U : Subgroup (GeomProP K F p)) {R R' : TauCeti.Place (Kbar K F) (coverGeomField f p n)}
    (hR : R.restrict (Kbar K F) (levelCoverField f p n U) =
      R'.restrict (Kbar K F) (levelCoverField f p n U)) :
    ∃ d ∈ U, (𝒞.C n).rationalPointOfSpec (SAV.specMap ι.toAlgHom ≫
        ConstantExtension.tensorCentre (𝒞.ηC n) (isFunctionField_coverGeomField hE) R') =
      (𝒞.C n).rationalPointOfSpec (SAV.specMap ι.toAlgHom ≫
          ConstantExtension.tensorCentre (𝒞.ηC n) (isFunctionField_coverGeomField hE) R) ≫
        (𝒞.τ n (θ ((d : GeomTate K F p) : TLevel (GeomProP K F p) (p ^ n)))).hom := by
  obtain ⟨σ₀, hσ₀, φ, hφ, rfl⟩ := exists_mem_geomPreimage_of_restrict_eq hF hcont hres hab hE U hR
  have hker : σ₀⁻¹ ∈ (res K F).ker := geomPreimage_le_ker_res U (inv_mem hσ₀)
  refine ⟨project K F p ⟨σ₀⁻¹, hker⟩, project_mem_of_mem_geomPreimage U (inv_mem hσ₀), ?_⟩
  have hφ' (z : coverGeomField f p n) : (φ z : Ω F) = (σ₀⁻¹)⁻¹ z := by
    rw [inv_inv]
    exact hφ z
  have hgen := 𝒞.specMap_tensorGenericPoint_baseChangeTransport ι n (hθ ⟨σ₀⁻¹, hker⟩) φ hφ'
  have h2 := ConstantExtension.rationalPointOfSpec_tensorCentre_equiv (𝒞.ηC n)
    (isFunctionField_coverGeomField hE) φ _ hgen R
  have hmap : R.map φ = TauCeti.Place.equivOfRingEquiv (RingEquiv.refl _) φ.toRingEquiv
      (fun c ↦ φ.commutes c) R :=
    TauCeti.Place.ext (Valuation.ext fun _ ↦ rfl)
  rw [hmap]
  ext1
  rw [Over.comp_left, SmoothProjCurve.rationalPointOfSpec_specMap_left,
    SmoothProjCurve.rationalPointOfSpec_specMap_left, h2, Over.comp_left, Category.assoc,
    SmoothProjCurve.baseChangeTransport_left_comp]
  simp only [Category.assoc]

end Centre

/-! ### Abel–Jacobi values under base change from `K̄` to `Ω` -/

section BaseChange

variable {K : Type} [Field K] {k : Type} [Field k] [Algebra K k] {Ω : Type} [Field Ω]
  [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω]

namespace SmoothProjCurve.AbelJacobiSystem

/-- **Abel–Jacobi values under base change from `K̄` to `Ω`**: for `e : K̄ → Ω` and points `x`,
`y'` of `(Y_k)_Ω` over the points `w`, `y` of `Y(K̄)`, the image of `AJ_y(w) ∈ J_Y(K̄)` along `e`
in `J_{Y_k}(Ω)` is the value at `x` of the Abel–Jacobi map of `Y_k` over `Ω` based at `y'`. Both
are read in `J_Y` by `AV.baseChange_ext`, where they agree by the coherence of Abel–Jacobi maps
under base change (`abelJacobi_baseChange`, `avTowerOver_inv_fst`). -/
theorem symm_toBaseChange_map_abelValue {Y : SmoothProjCurve K} (𝒥 : Y.AbelJacobiSystem)
    (e : k̄ K →ₐ[K] Ω) {y : Y.Point (k̄ K)} {w : SAV.spec K (k̄ K) ⟶ Y.toOver}
    {x y' : (Y.baseChangeCurve k).Point Ω}
    (hx : x.left ≫ (curveTowerIso k Ω Y).hom.left ≫ baseChangeProj Y.toOver e =
      Spec.map (CommRingCat.ofHom e.toRingHom) ≫ (Y.rationalPointOfSpec w).left)
    (hy : y'.left ≫ (curveTowerIso k Ω Y).hom.left ≫ baseChangeProj Y.toOver e =
      Spec.map (CommRingCat.ofHom e.toRingHom) ≫ y.left) :
    (AV.baseChangePointEquiv (k := Ω) ((ofTC 𝒥.J).baseChange k) Ω).symm
        (AV.toBaseChange (k := k) (ofTC 𝒥.J) ((ofTC 𝒥.J).map e
          (abelValue (ofTC 𝒥.J) (𝒥.abelJacobi (k̄ K) y) (AlgHom.id K _) w))) =
      Additive.ofMul (CartesianMonoidalCategory.toUnit (SAV.spec Ω Ω) ≫ x ≫
        (𝒥.baseChange k).abelJacobi Ω y') := by
  rw [baseChange_abelJacobi]
  refine (AddEquiv.symm_apply_eq _).mpr ?_
  apply AV.baseChange_ext
  rw [AV.toBaseChange_fst]
  have h1 := AV.baseChangePointEquiv_left (k := Ω) ((ofTC 𝒥.J).baseChange k) Ω
    (Additive.ofMul (CartesianMonoidalCategory.toUnit (SAV.spec Ω Ω) ≫ x ≫
      𝒥.baseChangeAbelJacobi k Ω y'))
  refine Eq.trans ?_
    (congrArg (· ≫ Limits.pullback.fst (ofTC 𝒥.J).sch.hom (AV.baseMap K k)) h1.symm)
  have hy₁ : (y' ≫ (curveTowerIso k Ω Y).hom).left ≫ baseChangeProj Y.toOver e =
      Spec.map (CommRingCat.ofHom e.toRingHom) ≫ y.left := by
    rw [Over.comp_left, Category.assoc]
    exact hy
  have hK := 𝒥.abelJacobi_baseChange (k̄ K) Ω e y _ hy₁
  have hu : (CartesianMonoidalCategory.toUnit (SAV.spec Ω Ω)).left = 𝟙 _ := by
    simp [SAV.spec]
  change (SAV.specMap e).left ≫ baseChangePoint (AlgHom.id K (k̄ K)) w ≫
      (𝒥.abelJacobi (k̄ K) y).left ≫ baseChangeFst 𝒥.J (k̄ K) =
    ((CartesianMonoidalCategory.toUnit (SAV.spec Ω Ω)).left ≫ x.left ≫
      (𝒥.baseChangeAbelJacobi k Ω y').left ≫ baseChangeFst (𝒥.J.baseChange k) Ω) ≫
      baseChangeFst 𝒥.J k
  simp only [baseChangeAbelJacobi, Over.comp_left, toOverHom_avTowerIso_inv, Category.assoc]
  rw [avTowerOver_inv_fst, ← hK, reassoc_of% hx, hu, Category.id_comp,
    SmoothProjCurve.rationalPointOfSpec_left, AV.specMap_left]

/-- **`g(AJ_{c₀}(y)) = AJ_{π(c₀)}(π(y))`** (draft §5, splitglobal.tex l.174–183). For maps
`π₁ : Y_k → C` and `π₂ : C → D` over `k`, `ψ : K̄ → k̄` and `j : k̄ → Ω`, the composite `g` of
`ψ`, `J_Y(k̄) = J_{Y_k}(k̄)` and the point maps of the Jacobian norms along `π₁` and `π₂` carries
`AJ_y(w)` to the value at `π(x)` of the Abel–Jacobi map of `D` over `Ω` based at `π(y')`, for
`π = π₂ ∘ π₁` and points `x`, `y'` of `(Y_k)_Ω` over `w`, `y` along `j ∘ ψ`
(`symm_map_pointHom_pushforward`, `symm_toBaseChange_map_abelValue`, `abelJacobi_pushforwardAt`).
-/
theorem symm_map_pointHom_pushforward_abelValue [PerfectField k] {Y : SmoothProjCurve K}
    (𝒥 : Y.AbelJacobiSystem) {C D : SmoothProjCurve k} (𝒥C : C.AbelJacobiSystem)
    (𝒥D : D.AbelJacobiSystem) (π₁ : (Y.baseChangeCurve k).toOver ⟶ C.toOver)
    (π₂ : C.toOver ⟶ D.toOver) (ψ : k̄ K →ₐ[K] k̄ k) (j : k̄ k →ₐ[k] Ω) {y : Y.Point (k̄ K)}
    {w : SAV.spec K (k̄ K) ⟶ Y.toOver} {x y' : (Y.baseChangeCurve k).Point Ω}
    (hx : x.left ≫ (curveTowerIso k Ω Y).hom.left ≫
        baseChangeProj Y.toOver ((j.restrictScalars K).comp ψ) =
      Spec.map (CommRingCat.ofHom ((j.restrictScalars K).comp ψ).toRingHom) ≫
        (Y.rationalPointOfSpec w).left)
    (hy : y'.left ≫ (curveTowerIso k Ω Y).hom.left ≫
        baseChangeProj Y.toOver ((j.restrictScalars K).comp ψ) =
      Spec.map (CommRingCat.ofHom ((j.restrictScalars K).comp ψ).toRingHom) ≫ y.left) :
    (AV.baseChangePointEquiv (k := Ω) (ofTC 𝒥D.J) Ω).symm ((ofTC 𝒥D.J).map j
      (((AbelianVariety.pointHom (𝒥C.pushforward 𝒥D π₂) (k̄ k)).comp
        ((AbelianVariety.pointHom ((𝒥.baseChange k).pushforward 𝒥C π₁) (k̄ k)).comp
          ((AV.toBaseChange (k := k) (L := k̄ k) (ofTC 𝒥.J)).comp
            ((ofTC 𝒥.J).map ψ))))
        (abelValue (ofTC 𝒥.J) (𝒥.abelJacobi (k̄ K) y) (AlgHom.id K _) w))) =
      Additive.ofMul (CartesianMonoidalCategory.toUnit (SAV.spec Ω Ω) ≫
        (x ≫ baseChangeMap (π₁ ≫ π₂) Ω) ≫ 𝒥D.abelJacobi Ω (y' ≫ baseChangeMap (π₁ ≫ π₂) Ω)) := by
  rw [symm_map_pointHom_pushforward 𝒥 𝒥C 𝒥D π₁ π₂ ψ j y',
    symm_toBaseChange_map_abelValue 𝒥 _ hx hy]
  apply congrArg Additive.ofMul
  change (CartesianMonoidalCategory.toUnit (SAV.spec Ω Ω) ≫ x ≫
      (𝒥.baseChange k).abelJacobi Ω y') ≫
    TauCeti.AlgebraicGeometry.AbelianVariety.Hom.toOverHom
      ((𝒥.baseChange k).pushforwardAt 𝒥D Ω (baseChangeMap (π₁ ≫ π₂) Ω) y') = _
  rw [Category.assoc, Category.assoc, abelJacobi_pushforwardAt, Category.assoc]

end SmoothProjCurve.AbelJacobiSystem

end BaseChange

/-! ### `ι(Σ R)` as an Abel–Jacobi value over `K̄` -/

section Abel

variable {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero K] {f : GK K F → Pi1 K F}
  {p : ℕ} [Fact p.Prime] (𝒞 : CoverTower f p)

/-- **`ι(Σ R)` is the Abel–Jacobi value of the centre of `R` over `K̄`**: the image along `ι` of
`coverAbel R` is the value of the Abel–Jacobi map of `𝒥 n` over `K̄`, based at `c₀ n`, at the
centre of `R` read over `K̄` (`SmoothProjCurve.AbelJacobiSystem.map_abelValue_of_baseChangeProj`,
as in `CoverTower.map_coverAbel_equivOfRingEquiv`). -/
theorem CoverTower.map_coverAbel_eq_abelValue (ι : Kbar K F ≃ₐ[K] k̄ K)
    (hE : ∀ n, IsCurveFunctionField K (coverField f p n)) (n : ℕ) [IsAlgClosed (Kbar K F)]
    [IsFractionRing (Kbar K F ⊗[K] coverField f p n) (coverGeomField f p n)]
    (R : TauCeti.Place (Kbar K F) (coverGeomField f p n)) :
    (ofTC (𝒞.𝒥 n).J).map ι.toAlgHom (coverAbel 𝒞 ι hE n R) =
      abelValue (ofTC (𝒞.𝒥 n).J) ((𝒞.𝒥 n).abelJacobi (k̄ K) (𝒞.c₀ n)) (AlgHom.id K _)
        (SAV.specMap ι.toAlgHom ≫
          ConstantExtension.tensorCentre (𝒞.ηC n) (isFunctionField_coverGeomField (hE n)) R) := by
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
  exact (𝒞.𝒥 n).map_abelValue_of_baseChangeProj ι.toAlgHom hy _

end Abel

/-! ### The local cover: deck transformations and `Z_n` -/

section Local

variable {K F : Type} [Field K] [Field F] [Algebra K F] {f : GK K F → Pi1 K F} {p : ℕ}
  [Fact p.Prime] (𝒞 : CoverTower f p) {k : Type} [Field k] [Algebra K k] {Ω : Type} [Field Ω]
  [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω]

/-- **`π_n ∘ φ` is invariant under the deck transformations of `p^b L + p^n T`** (draft §5,
splitglobal.tex l.15–20 and l.174–183; splitlocal.tex l.52–60). Let `σ'` be an automorphism of
`(C_{n,k})_Ω` over the deck transformation `τ_n(θ_n t)` of `C_{n,K̄}` along `e = j ∘ ι_K`
(`SmoothProjCurve.exists_aut_baseChange`), for `t ∈ p^b L + p^n T` (`bnSubgroup`). Through `φ`
and `isoC`, `σ'` is the translation of the local cover by the image `t'` of `θ_n t` in
`J[p^n](Ω)` (`CoverTower.deck_baseChange_comp_eq_translateT`); `t'` lies in the image `A` of
`p^b L' + p^n T` (`map_mem_of_mem_bnSubgroup`), under which `π_n` is invariant
(`CoverQuotient.invariant`). -/
theorem CoverTower.deck_comp_baseChangeMap_eq [CharZero K] [CharZero k] [IsAlgClosed Ω]
    (ιK : k̄ K →ₐ[K] k̄ k) (j : k̄ k →ₐ[k] Ω) {n : ℕ}
    {θT : Additive (TopologicalAbelianization (GeomProP K F p)) ≃+ 𝒞.T}
    {θn : TLevel (GeomProP K F p) (p ^ n) ≃* 𝒞.Deck n}
    (hθT : ∀ t : TopologicalAbelianization (GeomProP K F p),
      θn (t : TLevel (GeomProP K F p) (p ^ n)) =
        Multiplicative.ofAdd (TateModule.proj n (θT (Additive.ofMul t))))
    {z : (𝒞.X.baseChangeCurve k).Point k} {O : ValuationSubring k}
    {𝒢 : GoodModels (𝒞.𝒥X.baseChange k) z O} {V : ValuationSubring Ω}
    {hV : V.comap (algebraMap k Ω) = O}
    {L : Subgroup (TopologicalAbelianization (GeomProP K F p))}
    (hLθ : ∀ t, t ∈ L ↔
      ((Standard.tateMapEquiv ((ofTC 𝒞.𝒥X.J).baseChange k) p j
        (Standard.tateCongr p (AV.baseChangePointEquiv (k := k) (ofTC 𝒞.𝒥X.J) (k̄ k)).symm
          (Standard.tateMapEquiv (ofTC 𝒞.𝒥X.J) p ιK (θT (Additive.ofMul t))))) :
            tate (𝒞.𝒥X.baseChange k) Ω p) ∈ connected (𝒞.𝒥X.baseChange k) z 𝒢 hV p)
    {b : ℕ} (qZ : ZQuotient (𝒞.𝒥X.baseChange k) z 𝒢 Ω hV p b n) {C : SmoothProjCurve k}
    (isoC : C.toOver ≅ cover (𝒞.𝒥X.baseChange k) z (p ^ n))
    (φ : ((𝒞.C n).baseChangeCurve k).toOver ≅ C.toOver)
    (hφ : φ.hom ≫ isoC.hom ≫ toCurve (𝒞.𝒥X.baseChange k) z (p ^ n) ≫
      (curveSelfIso (X := 𝒞.X.baseChangeCurve k)).hom = (baseChangeOver K k).map (𝒞.π n))
    {t : TopologicalAbelianization (GeomProP K F p)} (ht : t ∈ bnSubgroup p L b n)
    (σ' : Aut (((𝒞.C n).baseChangeCurve k).baseChange Ω))
    (hσ : σ'.hom.left ≫ (SmoothProjCurve.curveTowerIso k Ω (𝒞.C n)).hom.left ≫
        SmoothProjCurve.baseChangeProj (𝒞.C n).toOver ((j.restrictScalars K).comp ιK) =
      (SmoothProjCurve.curveTowerIso k Ω (𝒞.C n)).hom.left ≫
        SmoothProjCurve.baseChangeProj (𝒞.C n).toOver ((j.restrictScalars K).comp ιK) ≫
          (𝒞.τ n (θn (t : TLevel (GeomProP K F p) (p ^ n)))).hom.left) :
    σ'.hom ≫ SmoothProjCurve.baseChangeMap (φ.hom ≫ isoC.hom ≫ qZ.π) Ω =
      SmoothProjCurve.baseChangeMap (φ.hom ≫ isoC.hom ≫ qZ.π) Ω := by
  let Λ : Additive (TopologicalAbelianization (GeomProP K F p)) ≃+
      tate (𝒞.𝒥X.baseChange k) Ω p :=
    θT.trans (((Standard.tateMapEquiv (ofTC 𝒞.𝒥X.J) p ιK).toAddEquiv.trans
      (Standard.tateCongr p
        (AV.baseChangePointEquiv (k := k) (ofTC 𝒞.𝒥X.J) (k̄ k)).symm).toAddEquiv).trans
      (Standard.tateMapEquiv ((ofTC 𝒞.𝒥X.J).baseChange k) p j).toAddEquiv)
  have hmem : Λ (Additive.ofMul t) ∈ levelSubmodule (𝒞.𝒥X.baseChange k) z 𝒢 hV p b n :=
    map_mem_of_mem_bnSubgroup Λ hLθ b n rfl ht
  -- The image of `θ_n t` in `J[p^n](Ω)`.
  have hcoe : ((TateModule.proj n (Λ (Additive.ofMul t)) :
      TateModuleLevel p ((ofTC (𝒞.𝒥X.baseChange k).J).Point Ω) n) :
        (ofTC (𝒞.𝒥X.baseChange k).J).Point Ω) =
      AV.toBaseChange (k := k) (ofTC 𝒞.𝒥X.J) ((ofTC 𝒞.𝒥X.J).map ((j.restrictScalars K).comp ιK)
        ((Multiplicative.toAdd (θn (t : TLevel (GeomProP K F p) (p ^ n))) :
          TateModuleLevel p ((ofTC 𝒞.𝒥X.J).Point (k̄ K)) n) : (ofTC 𝒞.𝒥X.J).Point (k̄ K))) := by
    rw [hθT, toAdd_ofAdd]
    have h := (AddEquiv.symm_apply_eq (AV.baseChangePointEquiv (k := k) (ofTC 𝒞.𝒥X.J) (k̄ k))).mpr
      (AV.baseChangePointEquiv_toBaseChange (k := k) (ofTC 𝒞.𝒥X.J)
        ((ofTC 𝒞.𝒥X.J).map ιK (TateModule.proj n (θT (Additive.ofMul t)) :
          (ofTC 𝒞.𝒥X.J).Point (k̄ K)))).symm
    change ((ofTC 𝒞.𝒥X.J).baseChange k).map j
        ((AV.baseChangePointEquiv (k := k) (ofTC 𝒞.𝒥X.J) (k̄ k)).symm
          ((ofTC 𝒞.𝒥X.J).map ιK (TateModule.proj n (θT (Additive.ofMul t)) :
            (ofTC 𝒞.𝒥X.J).Point (k̄ K)))) = _
    rw [h, AV.map_toBaseChange, ← SAV.AbVar.map_comp]
  have hχ := 𝒞.deck_baseChange_comp_eq_translateT ((j.restrictScalars K).comp ιK) n
    (φ.hom ≫ isoC.hom) (by rw [Category.assoc]; exact hφ)
    (θn (t : TLevel (GeomProP K F p) (p ^ n))) (TateModule.proj n (Λ (Additive.ofMul t))) hcoe
    σ' hσ
  change σ'.hom ≫ (baseChangeOver k Ω).map (φ.hom ≫ isoC.hom ≫ qZ.π) =
    (baseChangeOver k Ω).map (φ.hom ≫ isoC.hom ≫ qZ.π)
  rw [← Category.assoc φ.hom, Functor.map_comp, ← Category.assoc, hχ, Category.assoc,
    qZ.invariant _ (AddSubgroup.mem_map.mpr ⟨_, hmem, rfl⟩)]

/-- **`g ∘ ι ∘ Σ` takes the same value at places whose centres differ by a deck transformation
fixing `π_n ∘ φ`** (draft §5, splitglobal.tex l.174–183). Let the centres of `R` and `R'` on
`C_n(K̄)` differ by the deck transformation `τ_n(t)`, and let `σ'` be an automorphism of
`(C_{n,k})_Ω` over `τ_n(t)` along `e = j ∘ ι_K` under which `π_n ∘ φ` is invariant (as from
`CoverTower.deck_comp_baseChangeMap_eq`). For points `x`, `x σ'` of `(C_{n,k})_Ω` over the two
centres, `g(ι(Σ R))` and `g(ι(Σ R'))` are, after `j`, the Abel–Jacobi values of `π_n φ(x)` and
`π_n φ(x σ') = π_n φ(x)` on `J'_n` (`CoverTower.map_coverAbel_eq_abelValue`,
`SmoothProjCurve.AbelJacobiSystem.symm_map_pointHom_pushforward_abelValue`), and `j` is
injective. -/
theorem CoverTower.zQuotient_coverAbel_eq_of_deck [CharZero K] [CharZero k]
    (ι : Kbar K F ≃ₐ[K] k̄ K) (hE : ∀ n, IsCurveFunctionField K (coverField f p n))
    (ιv : Kbar K F →ₐ[K] k̄ k) (j : k̄ k →ₐ[k] Ω) {n : ℕ} [IsAlgClosed (Kbar K F)]
    [IsFractionRing (Kbar K F ⊗[K] coverField f p n) (coverGeomField f p n)]
    {z : (𝒞.X.baseChangeCurve k).Point k} {O : ValuationSubring k}
    {𝒢 : GoodModels (𝒞.𝒥X.baseChange k) z O} {V : ValuationSubring Ω}
    {hV : V.comap (algebraMap k Ω) = O} {b : ℕ}
    (qZ : ZQuotient (𝒞.𝒥X.baseChange k) z 𝒢 Ω hV p b n) (𝒥Z : qZ.curve.AbelJacobiSystem)
    {C : SmoothProjCurve k} (isoC : C.toOver ≅ cover (𝒞.𝒥X.baseChange k) z (p ^ n))
    (𝒥C : C.AbelJacobiSystem) (φ : ((𝒞.C n).baseChangeCurve k).toOver ≅ C.toOver)
    {t : 𝒞.Deck n} (σ' : Aut (((𝒞.C n).baseChangeCurve k).baseChange Ω))
    (hσ : σ'.hom.left ≫ (SmoothProjCurve.curveTowerIso k Ω (𝒞.C n)).hom.left ≫
        SmoothProjCurve.baseChangeProj (𝒞.C n).toOver
          ((j.restrictScalars K).comp (ιv.comp ι.symm.toAlgHom)) =
      (SmoothProjCurve.curveTowerIso k Ω (𝒞.C n)).hom.left ≫
        SmoothProjCurve.baseChangeProj (𝒞.C n).toOver
          ((j.restrictScalars K).comp (ιv.comp ι.symm.toAlgHom)) ≫ (𝒞.τ n t).hom.left)
    (hinv : σ'.hom ≫ SmoothProjCurve.baseChangeMap (φ.hom ≫ isoC.hom ≫ qZ.π) Ω =
      SmoothProjCurve.baseChangeMap (φ.hom ≫ isoC.hom ≫ qZ.π) Ω)
    {R R' : TauCeti.Place (Kbar K F) (coverGeomField f p n)}
    (hc : (𝒞.C n).rationalPointOfSpec (SAV.specMap ι.toAlgHom ≫
        ConstantExtension.tensorCentre (𝒞.ηC n) (isFunctionField_coverGeomField (hE n)) R') =
      (𝒞.C n).rationalPointOfSpec (SAV.specMap ι.toAlgHom ≫
          ConstantExtension.tensorCentre (𝒞.ηC n) (isFunctionField_coverGeomField (hE n)) R) ≫
        (𝒞.τ n t).hom) :
    ((AbelianVariety.pointHom (𝒥C.pushforward 𝒥Z (isoC.hom ≫ qZ.π)) (k̄ k)).comp
      ((AbelianVariety.pointHom (((𝒞.𝒥 n).baseChange k).pushforward 𝒥C φ.hom) (k̄ k)).comp
        ((AV.toBaseChange (k := k) (L := k̄ k) (ofTC (𝒞.𝒥 n).J)).comp
          (((ofTC (𝒞.𝒥 n).J).map (ιv.comp ι.symm.toAlgHom)).comp
            ((ofTC (𝒞.𝒥 n).J).map ι.toAlgHom))))) (coverAbel 𝒞 ι hE n R) =
    ((AbelianVariety.pointHom (𝒥C.pushforward 𝒥Z (isoC.hom ≫ qZ.π)) (k̄ k)).comp
      ((AbelianVariety.pointHom (((𝒞.𝒥 n).baseChange k).pushforward 𝒥C φ.hom) (k̄ k)).comp
        ((AV.toBaseChange (k := k) (L := k̄ k) (ofTC (𝒞.𝒥 n).J)).comp
          (((ofTC (𝒞.𝒥 n).J).map (ιv.comp ι.symm.toAlgHom)).comp
            ((ofTC (𝒞.𝒥 n).J).map ι.toAlgHom))))) (coverAbel 𝒞 ι hE n R') := by
  set e : k̄ K →ₐ[K] Ω := (j.restrictScalars K).comp (ιv.comp ι.symm.toAlgHom)
  -- Points of `(C_{n,k})_Ω` over points of `C_n(K̄)`.
  have hover (c : (𝒞.C n).Point (k̄ K)) :
      (SmoothProjCurve.extendPoint e c ≫
          (SmoothProjCurve.curveTowerIso k Ω (𝒞.C n)).inv).left ≫
        (SmoothProjCurve.curveTowerIso k Ω (𝒞.C n)).hom.left ≫
          SmoothProjCurve.baseChangeProj (𝒞.C n).toOver e =
        Spec.map (CommRingCat.ofHom e.toRingHom) ≫ c.left := by
    rw [Over.comp_left, Category.assoc, ← Category.assoc
      (SmoothProjCurve.curveTowerIso k Ω (𝒞.C n)).inv.left, ← Over.comp_left, Iso.inv_hom_id,
      Over.id_left, Category.id_comp]
    exact SmoothProjCurve.extendPoint_left_baseChangeProj e c
  have hx := hover ((𝒞.C n).rationalPointOfSpec (SAV.specMap ι.toAlgHom ≫
    ConstantExtension.tensorCentre (𝒞.ηC n) (isFunctionField_coverGeomField (hE n)) R))
  have hx' : ((SmoothProjCurve.extendPoint e ((𝒞.C n).rationalPointOfSpec
        (SAV.specMap ι.toAlgHom ≫ ConstantExtension.tensorCentre (𝒞.ηC n)
          (isFunctionField_coverGeomField (hE n)) R)) ≫
          (SmoothProjCurve.curveTowerIso k Ω (𝒞.C n)).inv) ≫ σ'.hom).left ≫
        (SmoothProjCurve.curveTowerIso k Ω (𝒞.C n)).hom.left ≫
          SmoothProjCurve.baseChangeProj (𝒞.C n).toOver e =
        Spec.map (CommRingCat.ofHom e.toRingHom) ≫ ((𝒞.C n).rationalPointOfSpec
          (SAV.specMap ι.toAlgHom ≫ ConstantExtension.tensorCentre (𝒞.ηC n)
            (isFunctionField_coverGeomField (hE n)) R')).left := by
    have h1 := congrArg (· ≫ (𝒞.τ n t).hom.left) hx
    rw [hc]
    simp only [Over.comp_left, Category.assoc] at h1 ⊢
    rw [hσ]
    exact h1
  -- The values, read in `J'_n(Ω)`.
  have key (R₀ : TauCeti.Place (Kbar K F) (coverGeomField f p n))
      {x₀ : ((𝒞.C n).baseChangeCurve k).Point Ω}
      (hx₀ : x₀.left ≫ (SmoothProjCurve.curveTowerIso k Ω (𝒞.C n)).hom.left ≫
          SmoothProjCurve.baseChangeProj (𝒞.C n).toOver e =
        Spec.map (CommRingCat.ofHom e.toRingHom) ≫ ((𝒞.C n).rationalPointOfSpec
          (SAV.specMap ι.toAlgHom ≫ ConstantExtension.tensorCentre (𝒞.ηC n)
            (isFunctionField_coverGeomField (hE n)) R₀)).left) :
      (AV.baseChangePointEquiv (k := Ω) (ofTC 𝒥Z.J) Ω).symm ((ofTC 𝒥Z.J).map j
        (((AbelianVariety.pointHom (𝒥C.pushforward 𝒥Z (isoC.hom ≫ qZ.π)) (k̄ k)).comp
          ((AbelianVariety.pointHom (((𝒞.𝒥 n).baseChange k).pushforward 𝒥C φ.hom) (k̄ k)).comp
            ((AV.toBaseChange (k := k) (L := k̄ k) (ofTC (𝒞.𝒥 n).J)).comp
              (((ofTC (𝒞.𝒥 n).J).map (ιv.comp ι.symm.toAlgHom)).comp
                ((ofTC (𝒞.𝒥 n).J).map ι.toAlgHom))))) (coverAbel 𝒞 ι hE n R₀))) =
        Additive.ofMul (CartesianMonoidalCategory.toUnit (SAV.spec Ω Ω) ≫
          (x₀ ≫ SmoothProjCurve.baseChangeMap (φ.hom ≫ isoC.hom ≫ qZ.π) Ω) ≫
            𝒥Z.abelJacobi Ω (SmoothProjCurve.extendPoint e (𝒞.c₀ n) ≫
              (SmoothProjCurve.curveTowerIso k Ω (𝒞.C n)).inv ≫
                SmoothProjCurve.baseChangeMap (φ.hom ≫ isoC.hom ≫ qZ.π) Ω)) := by
    have h := SmoothProjCurve.AbelJacobiSystem.symm_map_pointHom_pushforward_abelValue (𝒞.𝒥 n)
      𝒥C 𝒥Z φ.hom (isoC.hom ≫ qZ.π) (ιv.comp ι.symm.toAlgHom) j hx₀ (hover (𝒞.c₀ n))
    rw [← 𝒞.map_coverAbel_eq_abelValue ι hE n R₀, Category.assoc] at h
    exact h
  have hP : ((SmoothProjCurve.extendPoint e ((𝒞.C n).rationalPointOfSpec
      (SAV.specMap ι.toAlgHom ≫ ConstantExtension.tensorCentre (𝒞.ηC n)
        (isFunctionField_coverGeomField (hE n)) R)) ≫
        (SmoothProjCurve.curveTowerIso k Ω (𝒞.C n)).inv) ≫ σ'.hom) ≫
          SmoothProjCurve.baseChangeMap (φ.hom ≫ isoC.hom ≫ qZ.π) Ω =
      (SmoothProjCurve.extendPoint e ((𝒞.C n).rationalPointOfSpec
        (SAV.specMap ι.toAlgHom ≫ ConstantExtension.tensorCentre (𝒞.ηC n)
          (isFunctionField_coverGeomField (hE n)) R)) ≫
          (SmoothProjCurve.curveTowerIso k Ω (𝒞.C n)).inv) ≫
          SmoothProjCurve.baseChangeMap (φ.hom ≫ isoC.hom ≫ qZ.π) Ω := by
    rw [Category.assoc, hinv]
  apply PointKummer.map_injective (ofTC 𝒥Z.J) j (RingHom.injective j.toRingHom)
  apply (AV.baseChangePointEquiv (k := Ω) (ofTC 𝒥Z.J) Ω).symm.injective
  refine (key R hx).trans (Eq.trans (congrArg Additive.ofMul ?_) (key R' hx').symm)
  rw [hP]

end Local

end SectionConjecture
