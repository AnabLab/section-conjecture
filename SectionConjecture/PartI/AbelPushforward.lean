import SectionConjecture.Standard.AbelJacobiTheorem
import SectionConjecture.Foundations.AbelJacobiBaseChange
import SectionConjecture.Foundations.LogHom
import TauCeti.FieldTheory.FunctionField.Divisor.Conorm
import TauCeti.FieldTheory.FunctionField.Place.Extension.Degree
import SectionConjecture.Standard.FractionTensorDegree

/-!
# Abel–Jacobi values under a finite map of curves

Inputs of `homPoint_pushforward_normalizedAbel` (`PartI/NormalizedAbel.lean`): let `π : Y → X` be
a map of curves over `K` compatible with generic points `Spec K(Y) → Y` and `Spec K(X) → X`, and
`k/K` algebraically closed, with `L_X = Frac(k ⊗_K K(X)) ⊆ L_Y = Frac(k ⊗_K K(Y))`.

* `homPoint_pushforward_abelValue`: `π_*(AJ_z(w)) = AJ_{π z}(π w)` for points `z, w ∈ Y(k)`
  (from `AbelJacobiSystem.abelJacobi_pushforward`);
* `abelSum_conorm_eq_finrank_smul`: summing a function of the place below over the conorm of a
  divisor multiplies the sum by `[L_Y : L_X]`, since over an algebraically closed field the
  ramification indices above a place add up to the degree (TauCeti's fundamental identity);
* `tensorCentre_comp_restrict`: the centre of a place of `L_Y` maps to the centre of the place of
  `L_X` below it;
* `fractionAlgebra`: the inclusion `L_X → L_Y` induced by `K(X) ⊆ K(Y)`, with
  `finrank_fractionAlgebra`: `[L_Y : L_X] = [K(Y) : K(X)]`.
-/

noncomputable section

namespace SectionConjecture

open AlgebraicGeometry CategoryTheory SAV AbelKummer ConstantExtension
open TauCeti.AlgebraicGeometry (WeilDivisor)
open scoped TensorProduct

/-! ### Sums of Abel values over divisors -/

section AbelSum

variable {k F : Type} [Field k] [Field F] [Algebra k F]

/-- An additive map commutes with sums over divisors. -/
theorem map_abelSum {A B : Type*} [AddCommGroup A] [AddCommGroup B] (h : A →+ B)
    (α : TauCeti.Place k F → A) (D : TauCeti.Divisor k F) :
    h (abelSum α D) = abelSum (fun R ↦ h (α R)) D := by
  induction D using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add D E hD hE => simp only [map_add, hD, hE]
  | single P n => rw [abelSum_single, abelSum_single, map_zsmul]

/-- Scaling the summands scales the sum. -/
theorem abelSum_nsmul {A : Type*} [AddCommGroup A] (d : ℕ) (α : TauCeti.Place k F → A)
    (D : TauCeti.Divisor k F) :
    abelSum (fun R ↦ d • α R) D = d • abelSum α D := by
  induction D using Finsupp.induction_linear with
  | zero => simp only [map_zero, nsmul_zero]
  | add D E hD hE => simp only [map_add, hD, hE, nsmul_add]
  | single P n => rw [abelSum_single, abelSum_single, smul_comm]

end AbelSum

section Conorm

variable {k F F' : Type} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']
  [Algebra F F'] [IsScalarTower k F F'] [FiniteDimensional F F']

/-- **Sums over a conorm.** Summing a function of the place below over the conorm
`Con D = Σ_P D(P) Σ_{P' ∣ P} e(P' ∣ P) P'` weights the value at `P` by the sum of the ramification
indices above `P`. -/
theorem abelSum_conorm {A : Type*} [AddCommGroup A] (β : TauCeti.Place k F → A)
    (D : TauCeti.Divisor k F) :
    abelSum (fun P' : TauCeti.Place k F' ↦ β (P'.restrict k F)) (TauCeti.Divisor.conorm k F' D) =
      abelSum (fun P ↦ (∑ P' ∈ (TauCeti.Place.finite_setOf_restrict_eq (k' := k) (F' := F')
        k F P).toFinset, TauCeti.Place.ramificationIdx F P') • β P) D := by
  induction D using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add D E hD hE => simp only [map_add, hD, hE]
  | single P n =>
    rw [WeilDivisor.single_eq_zsmul_ofPoint, map_zsmul, map_zsmul, map_zsmul,
      TauCeti.Divisor.conorm_ofPoint, WeilDivisor.ofFinsetWithMultiplicity_eq_sum, map_sum,
      WeilDivisor.ofPoint, abelSum_single, one_smul, Finset.sum_smul]
    congr 1
    refine Finset.sum_congr rfl fun P' hP' ↦ ?_
    rw [map_zsmul, WeilDivisor.ofPoint, abelSum_single, one_smul,
      (Set.Finite.mem_toFinset _).1 hP', natCast_zsmul]

/-- Over an algebraically closed field of constants, the ramification indices of the places above
a place add up to the degree: all relative degrees are `1` in the fundamental identity. -/
theorem sum_ramificationIdx_eq_finrank [IsAlgClosed k] (hF : TauCeti.IsFunctionField k F)
    (hF' : TauCeti.IsFunctionField k F') (P : TauCeti.Place k F) :
    ∑ P' ∈ (TauCeti.Place.finite_setOf_restrict_eq (k' := k) (F' := F') k F P).toFinset,
      TauCeti.Place.ramificationIdx F P' = Module.finrank F F' := by
  rw [← TauCeti.Place.sum_ramificationIdx_mul_relativeDegree_eq_finrank_of_isFunctionField
    (k' := k) (F' := F') k F hF P
    (s := (TauCeti.Place.finite_setOf_restrict_eq (k' := k) (F' := F') k F P).toFinset)
    fun _ ↦ Set.Finite.mem_toFinset _]
  refine Finset.sum_congr rfl fun P' _ ↦ ?_
  have h := TauCeti.Place.degree_eq_degree_restrict_mul_relativeDegree k F P'
  rw [P'.degree_eq_one_of_isAlgClosed_of_isFunctionField hF',
    (P'.restrict k F).degree_eq_one_of_isAlgClosed_of_isFunctionField hF, one_mul] at h
  rw [← h, mul_one]

/-- Summing a function of the place below over the conorm multiplies the sum by the degree,
over an algebraically closed field of constants. -/
theorem abelSum_conorm_eq_finrank_smul [IsAlgClosed k] (hF : TauCeti.IsFunctionField k F)
    (hF' : TauCeti.IsFunctionField k F') {A : Type*} [AddCommGroup A]
    (β : TauCeti.Place k F → A) (D : TauCeti.Divisor k F) :
    abelSum (fun P' : TauCeti.Place k F' ↦ β (P'.restrict k F)) (TauCeti.Divisor.conorm k F' D) =
      Module.finrank F F' • abelSum β D := by
  rw [abelSum_conorm]
  simp_rw [sum_ramificationIdx_eq_finrank hF hF']
  exact abelSum_nsmul _ β D

end Conorm

/-! ### Pushforward of Abel–Jacobi values -/

section Pushforward

variable {K k : Type} [Field K] [Field k] [Algebra K k]

/-- A homomorphism of abelian varieties respects the group laws of the schemes of `ofTC`. -/
instance isMonHom_toOverHom_ofTC {A B : TauCeti.AlgebraicGeometry.AbelianVariety K} (f : A ⟶ B) :
    IsMonHom (M := (ofTC A).sch) (N := (ofTC B).sch)
      (TauCeti.AlgebraicGeometry.AbelianVariety.Hom.toOverHom f) :=
  inferInstanceAs (IsMonHom (TauCeti.AlgebraicGeometry.AbelianVariety.Hom.toOverHom f))

/-- The rational point of `X_k` given by the image of a point of `Y`. -/
theorem rationalPointOfSpec_comp_baseChangeMap {X Y : SmoothProjCurve K}
    (π : Y.toOver ⟶ X.toOver) (v : spec K k ⟶ Y.toOver) :
    Y.rationalPointOfSpec v ≫ SmoothProjCurve.baseChangeMap π k =
      X.rationalPointOfSpec (v ≫ π) := by
  ext1
  apply Limits.pullback.hom_ext
  · simp only [SmoothProjCurve.rationalPointOfSpec, Over.comp_left, Over.homMk_left,
      Over.pullback_map_left, Category.assoc]
    erw [Limits.pullback.lift_fst, Limits.pullback.lift_fst_assoc, Limits.pullback.lift_fst]
  · simp only [SmoothProjCurve.rationalPointOfSpec, Over.comp_left, Over.homMk_left,
      Over.pullback_map_left, Category.assoc]
    erw [Limits.pullback.lift_snd, Limits.pullback.lift_snd, Limits.pullback.lift_snd]

/-- **Pushforward of Abel–Jacobi values.** For `π : Y → X` over a perfect field and `z, w ∈ Y(k)`,
the pushforward `π_* : J_Y → J_X` sends `AJ_z(w)` to `AJ_{π z}(π w)`
(`AbelJacobiSystem.abelJacobi_pushforward`). -/
theorem homPoint_pushforward_abelValue [PerfectField K] {X Y : SmoothProjCurve K}
    (𝒥X : X.AbelJacobiSystem) (𝒥Y : Y.AbelJacobiSystem) (π : Y.toOver ⟶ X.toOver)
    (z w : spec K k ⟶ Y.toOver) :
    AV.homPoint (A := ofTC 𝒥Y.J) (A' := ofTC 𝒥X.J)
        (TauCeti.AlgebraicGeometry.AbelianVariety.Hom.toOverHom (𝒥Y.pushforward 𝒥X π)) k
        (abelValue (ofTC 𝒥Y.J) (𝒥Y.abelJacobi k (Y.rationalPointOfSpec z)) (AlgHom.id K k) w) =
      abelValue (ofTC 𝒥X.J) (𝒥X.abelJacobi k (X.rationalPointOfSpec (z ≫ π))) (AlgHom.id K k)
        (w ≫ π) := by
  have hp : (𝒥Y.abelJacobi k (Y.rationalPointOfSpec z)).left ≫
      (TauCeti.AlgebraicGeometry.AbelianVariety.Hom.toOverHom
        (TauCeti.AlgebraicGeometry.AbelianVariety.Hom.baseChange (𝒥Y.pushforward 𝒥X π) k)).left =
      (SmoothProjCurve.baseChangeMap π k).left ≫
        (𝒥X.abelJacobi k (X.rationalPointOfSpec (z ≫ π))).left := by
    rw [← rationalPointOfSpec_comp_baseChangeMap]
    exact congrArg Over.Hom.left
      (𝒥Y.abelJacobi_pushforward 𝒥X π k (Y.rationalPointOfSpec z))
  have hw : baseChangePoint (AlgHom.id K k) w ≫ (SmoothProjCurve.baseChangeMap π k).left =
      baseChangePoint (AlgHom.id K k) (w ≫ π) := by
    have h := congrArg Over.Hom.left (rationalPointOfSpec_comp_baseChangeMap π w)
    rwa [Over.comp_left, SmoothProjCurve.rationalPointOfSpec_left,
      SmoothProjCurve.rationalPointOfSpec_left] at h
  apply Additive.toMul.injective
  apply Over.OverMorphism.ext
  change (baseChangePoint (AlgHom.id K k) w ≫ (𝒥Y.abelJacobi k (Y.rationalPointOfSpec z)).left ≫
      SmoothProjCurve.baseChangeFst 𝒥Y.J k) ≫
        (TauCeti.AlgebraicGeometry.AbelianVariety.Hom.toOverHom (𝒥Y.pushforward 𝒥X π)).left =
    baseChangePoint (AlgHom.id K k) (w ≫ π) ≫
      (𝒥X.abelJacobi k (X.rationalPointOfSpec (z ≫ π))).left ≫
        SmoothProjCurve.baseChangeFst 𝒥X.J k
  rw [Category.assoc, Category.assoc, ← toOverHom_baseChange_fst (L := k), reassoc_of% hp,
    reassoc_of% hw]

end Pushforward

/-! ### The inclusion of the function fields over `k` -/

section Fraction

variable {K k EX EY LX LY : Type} [Field K] [Field k] [Algebra K k]
  [Field EX] [Algebra K EX] [Field EY] [Algebra K EY] [Algebra EX EY] [IsScalarTower K EX EY]
  [Field LX] [Algebra k LX] [Algebra (k ⊗[K] EX) LX] [IsScalarTower k (k ⊗[K] EX) LX]
  [IsFractionRing (k ⊗[K] EX) LX]
  [Field LY] [Algebra k LY] [Algebra (k ⊗[K] EY) LY] [IsScalarTower k (k ⊗[K] EY) LY]
  [IsFractionRing (k ⊗[K] EY) LY]

variable (K k EX EY) in
/-- The map `k ⊗_K E_X → k ⊗_K E_Y` induced by `E_X ⊆ E_Y`. -/
abbrev tensorInclusion : k ⊗[K] EX →ₐ[k] k ⊗[K] EY :=
  Algebra.TensorProduct.map (AlgHom.id k k) (IsScalarTower.toAlgHom K EX EY)

/-- `k ⊗_K E_X → k ⊗_K E_Y` is injective, since `k` is flat over `K`. -/
theorem tensorInclusion_injective : Function.Injective (tensorInclusion K k EX EY) := by
  have h : (tensorInclusion K k EX EY : k ⊗[K] EX → k ⊗[K] EY) =
      LinearMap.lTensor k (IsScalarTower.toAlgHom K EX EY).toLinearMap := by
    funext z
    induction z using TensorProduct.inductionOn with
    | tmul a b => rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  rw [h]
  exact Module.Flat.lTensor_preserves_injective_linearMap _
    (IsScalarTower.toAlgHom K EX EY).injective

variable (K k EX EY LX LY) in
/-- **The inclusion `L_X → L_Y`** of the fraction fields of `k ⊗_K E_X` and `k ⊗_K E_Y`, extending
`tensorInclusion`. -/
abbrev fractionAlgebra : Algebra LX LY :=
  let _ : IsDomain (k ⊗[K] EX) :=
    Function.Injective.isDomain (algebraMap (k ⊗[K] EX) LX) (IsFractionRing.injective _ LX)
  (IsFractionRing.lift (A := k ⊗[K] EX) (K := LX)
    (g := (algebraMap (k ⊗[K] EY) LY).comp (tensorInclusion K k EX EY).toRingHom)
    ((IsFractionRing.injective (k ⊗[K] EY) LY).comp tensorInclusion_injective)).toAlgebra

omit [Algebra k LX] [IsScalarTower k (k ⊗[K] EX) LX] [Algebra k LY]
  [IsScalarTower k (k ⊗[K] EY) LY] in
/-- `fractionAlgebra` extends `tensorInclusion`. -/
theorem fractionAlgebra_algebraMap (z : k ⊗[K] EX) :
    letI := fractionAlgebra K k EX EY LX LY
    algebraMap LX LY (algebraMap (k ⊗[K] EX) LX z) =
      algebraMap (k ⊗[K] EY) LY (tensorInclusion K k EX EY z) := by
  let _ : IsDomain (k ⊗[K] EX) :=
    Function.Injective.isDomain (algebraMap (k ⊗[K] EX) LX) (IsFractionRing.injective _ LX)
  exact IsFractionRing.lift_algebraMap _ z

/-- The constants of `L_X` go to the constants of `L_Y`. -/
theorem fractionAlgebra_isScalarTower :
    letI := fractionAlgebra K k EX EY LX LY
    IsScalarTower k LX LY := by
  let _ := fractionAlgebra K k EX EY LX LY
  refine IsScalarTower.of_algebraMap_eq fun c ↦ ?_
  rw [IsScalarTower.algebraMap_apply k (k ⊗[K] EX) LX c,
    IsScalarTower.algebraMap_apply k (k ⊗[K] EY) LY c]
  exact ((fractionAlgebra_algebraMap _).trans (congrArg _ (AlgHom.commutes _ c))).symm

omit [Algebra k LX] [IsScalarTower k (k ⊗[K] EX) LX] [Algebra k LY]
  [IsScalarTower k (k ⊗[K] EY) LY] in
/-- The degree of `L_Y` over `L_X` is `[E_Y : E_X]` (`finrank_fractionRing_tensor`). -/
theorem finrank_fractionAlgebra [FiniteDimensional EX EY] :
    letI := fractionAlgebra K k EX EY LX LY
    Module.finrank LX LY = Module.finrank EX EY := by
  let _ := fractionAlgebra K k EX EY LX LY
  exact finrank_fractionRing_tensor fractionAlgebra_algebraMap

/-- **The centre of a place of `L_Y` maps to the centre of the place of `L_X` below it.** Let
`π : Y → X` be compatible with the generic points `η_Y`, `η_X` over `E_X ⊆ E_Y`, and `L_X → L_Y` an
inclusion extending `tensorInclusion`. For a place `R` of `L_Y` with valuation ring `O_R`, the
centre `z_R ∈ Y(k)` is the residue point of the lift `Spec O_R → Y_k` of the generic point
(`ConstantExtension.tensorCentre`). Composed with `π_k`, that lift and the lift for the place
`R ∩ L_X` restricted along `O_{R ∩ L_X} → O_R` both extend the generic point of `X_k` composed with
`Spec L_Y → Spec L_X`, so they agree (uniqueness in the valuative criterion: `X_k` is separated).
The map `O_{R ∩ L_X} → O_R` is local, so it is compatible with the residue maps to `k`. -/
theorem tensorCentre_comp_restrict [IsAlgClosed k] [Algebra LX LY] [IsScalarTower k LX LY]
    [Algebra.IsIntegral LX LY] {X Y : SmoothProjCurve K} (π : Y.toOver ⟶ X.toOver)
    (ηX : spec K EX ⟶ X.toOver) (ηY : spec K EY ⟶ Y.toOver)
    (hπ : ηY ≫ π = specMap (IsScalarTower.toAlgHom K EX EY) ≫ ηX)
    (hLX : TauCeti.IsFunctionField k LX) (hLY : TauCeti.IsFunctionField k LY)
    (hc : ∀ z : k ⊗[K] EX, algebraMap LX LY (algebraMap (k ⊗[K] EX) LX z) =
      algebraMap (k ⊗[K] EY) LY (tensorInclusion K k EX EY z))
    (R : TauCeti.Place k LY) :
    tensorCentre ηY hLY R ≫ π = tensorCentre ηX hLX (R.restrict k LX) := by
  sorry

end Fraction

end SectionConjecture
