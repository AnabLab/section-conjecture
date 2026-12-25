import SectionConjecture.PartI.TensorCentre
import SectionConjecture.Standard.JacobianGenus
import TauCeti.AlgebraicGeometry.Scheme.FunctionField
import SectionConjecture.PartI.AbelKummer
import SectionConjecture.PartI.AbelFactor
import SectionConjecture.Foundations.AbelJacobiSystem
import OAI.NumberTheory.Transcendence.Geo.Point.LocalYoneda
import SectionConjecture.Standard.AbelJacobiComparison
import SectionConjecture.Standard.RationalCurvePoints
import SectionConjecture.Standard.DualRestriction
import SectionConjecture.PartI.AbelTrace
import SectionConjecture.PartI.AbelClass

/-!
# Abel's theorem and Jacobi inversion for a Jacobian

Inputs of `Standard.nonempty_galoisAbelData` (`Standard/TatePairing.lean`). For a curve `X/K` with
generic point `η : Spec E → X` and a field `k/K`, the function field of `X_k` is the fraction field
`L` of `k ⊗_K E`, and over algebraically closed `k` the places of `L` are the points of `X(k)`
(`ConstantExtension.tensorCentre`). Here:

* `SmoothProjCurve.exists_genericPoint`: the generic point, as a flat monomorphism
  `Spec K(X) → X` over `K`;
* `SmoothProjCurve.isDomain_tensor`, `SmoothProjCurve.isFunctionField_tensor`: `k ⊗_K K(X)` is a
  domain, and its fraction field is a function field of one variable over `k`;
* `JacobianData.abel_jacobi`: over algebraically closed `k`, the Abel–Jacobi map at a point of
  `X(k)`, read on the places of `L`, identifies `Pic⁰(L)` with the `k`-points of the Jacobian;
* `abelValue_specMap`: for a coherent system of Abel–Jacobi maps, `σ ∈ Aut(k/K)` moves the
  Abel–Jacobi value at `z` to the value at `σ(z)`, up to a translation that does not depend on `z`
  (from `abelJacobi_baseChange` and `abelJacobi_translate`).
-/

namespace SectionConjecture

open AlgebraicGeometry CategoryTheory SAV AbelKummer ConstantExtension
open scoped TensorProduct

variable {K : Type} [Field K]

namespace SmoothProjCurve

/-- A smooth projective curve has a generic point: a flat monomorphism `Spec E → X` over `K` from
the spectrum of a field, namely `E = K(X)`. -/
theorem exists_genericPoint (X : SmoothProjCurve K) :
    ∃ (E : Type) (_ : Field E) (_ : Algebra K E) (η : spec K E ⟶ X.toOver),
      Flat η.left ∧ Mono η.left := by
  have : IsIntegral X.toOver.left :=
    GeometricallyIntegral.isIntegral_of_subsingleton X.toOver.hom
  let Y := X.toOver.left
  let g := Y.fromSpecStalk (genericPoint Y)
  let φ : CommRingCat.of K ⟶ Y.functionField := Spec.preimage (g ≫ X.toOver.hom)
  let : Algebra K Y.functionField := φ.hom.toAlgebra
  refine ⟨Y.functionField, inferInstance, inferInstance, Over.homMk g ?_, ?_, ?_⟩
  · change g ≫ X.toOver.hom = Spec.map φ
    rw [Spec.map_preimage]
  · change Flat g
    infer_instance
  · change Mono g
    infer_instance

variable {E : Type} [Field E] [Algebra K E]

/-- **Standard result.** For a curve `X/K` with generic point `η : Spec E → X` (a flat
monomorphism from the spectrum of a field, so `E = K(X)`) and any field `k/K`, the ring
`k ⊗_K K(X)` is a domain. It is a localization of `k ⊗_K 𝒪(U) = 𝒪(U_k)` for a nonempty affine
open `U ⊆ X`, and `X_k` is integral because `X` is geometrically integral (Stacks Project,
Definition 33.9.1, Tag 020H).

We transport geometric integrality of the function field along the equivalence given by
the flat monomorphism. -/
theorem isDomain_tensor (X : SmoothProjCurve K) (η : spec K E ⟶ X.toOver) (hflat : Flat η.left)
    (hmono : Mono η.left) (k : Type) [Field k] [Algebra K k] : IsDomain (k ⊗[K] E) := by
  let : X.toOver.left.Over (Spec (.of K)) := ⟨X.toOver.hom⟩
  have : IsIntegral X.toOver.left := GeometricallyIntegral.isIntegral_of_subsingleton X.toOver.hom
  have : GeometricallyIntegral (X.toOver.left ↘ Spec (.of K)) :=
    inferInstanceAs (GeometricallyIntegral X.toOver.hom)
  obtain ⟨t⟩ := JacobianGenus.exists_genericEquiv (K := K) (E := E) η.left η.w
  let e := (Algebra.TensorProduct.comm K k E).trans
    (Algebra.TensorProduct.congr t (AlgEquiv.refl : k ≃ₐ[K] k))
  exact Function.Injective.isDomain e e.injective

/-- **Standard result.** For a curve `X/K` with generic point `η : Spec E → X` and any field
`k/K`, the fraction field `L` of `k ⊗_K K(X)` is an algebraic function field of one variable over
`k`: finite over `k(x)` for some `x` transcendental over `k` (H. Stichtenoth, *Algebraic Function
Fields and Codes*, 2nd ed., Springer, 2009, Definition 1.1.1). `L` is the function field of the
integral curve `X_k` (`isDomain_tensor`), finitely generated over `k`, of transcendence degree
`dim X_k = dim X = 1` (Stacks Project, Lemma 10.116.1, Tag 00P0, and Lemma 10.116.5, Tag 07NB).

The base-changed generic morphism identifies this field with the function field of the
base-changed curve. -/
theorem isFunctionField_tensor (X : SmoothProjCurve K) (η : spec K E ⟶ X.toOver)
    (hflat : Flat η.left) (hmono : Mono η.left) (k L : Type) [Field k] [Algebra K k] [Field L]
    [Algebra k L] [Algebra (k ⊗[K] E) L] [IsScalarTower k (k ⊗[K] E) L]
    [IsFractionRing (k ⊗[K] E) L] : TauCeti.IsFunctionField k L := by
  let Y := X.baseChangeModel k
  let ξ : spec k L ⟶ Y.toOver := tensorGenericPoint (k := k) (L := L) η
  have : Flat ξ.left := tensorGenericPoint_flat η hflat
  have : Mono ξ.left := tensorGenericPoint_mono η hmono
  let : Y.toOver.left.Over (Spec (.of k)) := ⟨Y.toOver.hom⟩
  have : IsIntegral Y.toOver.left := GeometricallyIntegral.isIntegral_of_subsingleton Y.toOver.hom
  have : LocallyOfFiniteType (Y.toOver.left ↘ Spec (.of k)) :=
    inferInstanceAs (LocallyOfFiniteType Y.toOver.hom)
  obtain ⟨t⟩ := JacobianGenus.exists_genericEquiv (K := k) (E := L) ξ.left ξ.w
  have : Algebra.EssFiniteType k L := .of_surjective t.symm.toAlgHom t.symm.surjective
  have h : TauCeti.IsFunctionField k Y.toOver.left.functionField :=
    (TauCeti.AlgebraicGeometry.isFunctionField_functionField_iff (X := Y.toOver.left) k).mpr
      Y.dim_eq_one
  exact TauCeti.isFunctionField_iff_trdeg_eq_one.mpr (t.trdeg_eq.trans h.trdeg_eq_one)

end SmoothProjCurve

section AbelPrincipal

variable {k F : Type} [Field k] [Field F] [Algebra k F]

/-- An additive map commutes with sums over divisors. -/
theorem map_abelSum {A B : Type*} [AddCommGroup A] [AddCommGroup B] (h : A →+ B)
    (α : TauCeti.Place k F → A) (D : TauCeti.Divisor k F) :
    h (abelSum α D) = abelSum (fun R ↦ h (α R)) D := by
  induction D using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add D E hD hE => simp only [map_add, hD, hE]
  | single P n => rw [abelSum_single, abelSum_single, map_zsmul]

open scoped CategoryTheory.MonObj

/-- Abel's theorem for a morphism to an abelian variety. Take the trace of the
generic value over a separating parameter and specialize its constant value at
zero and infinity. -/
theorem abelSum_abelValue_principal {E L : Type} [Field E] [Algebra K E] [Algebra K k]
    [IsAlgClosed k] [Field L] [Algebra k L] [Algebra (k ⊗[K] E) L]
    [IsScalarTower k (k ⊗[K] E) L] [IsFractionRing (k ⊗[K] E) L] {X : SmoothProjCurve K}
    (J : TauCeti.AlgebraicGeometry.AbelianVariety K) (a : X.baseChange k ⟶ (J.baseChange k).toOver)
    (ξ : spec K E ⟶ X.toOver) (hL : TauCeti.IsFunctionField k L) (f : Lˣ) :
    abelSum (fun R ↦ abelValue (ofTC J) a (AlgHom.id K k) (tensorCentre ξ hL R))
      (TauCeti.Divisor.principal hL f) = 0 := by
  let A := ofTC (J.baseChange k)
  let p : A.Point L := Additive.ofMul (tensorGenericPoint ξ ≫ a)
  let β := fun R : TauCeti.Place k L ↦ (Additive.ofMul
    (CartesianMonoidalCategory.toUnit (spec k k) ≫
      X.rationalPointOfSpec (tensorCentre ξ hL R) ≫ a) : A.Point k)
  have he := abelSum_principal_of_specializesAt hL A p β
    (specializesAt_tensorCentre ξ hL A a) (ratFunc_points_constant A) f
  let e := (baseChangeAbVarPointEquiv (E := k) (L := k) J).symm.toAddMonoidHom
  have h := (map_abelSum e β (TauCeti.Divisor.principal hL f)).symm
  simp only [abelValue_id_eq]
  exact h.trans ((congrArg e he).trans (map_zero _))

end AbelPrincipal

open OAI.NumberTheory.Transcendence
  OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods
  OAI.AlgebraicGeometry.FunctionFieldBSD in
set_option maxHeartbeats 400000 in
/-- Abel's theorem and Jacobi inversion for the Jacobian. Let `𝒥` be a
Jacobian of a curve `X/K` (`JacobianData`), `η : Spec E → X` its generic point, `k/K`
algebraically closed, and `L = Frac(k ⊗_K E)` the function field of `X_k`. The places of `L` are
the points of `X(k)`, by their centres (`ConstantExtension.tensorCentre`). Let `α(R)` be the value
of the Abel–Jacobi map `𝒥.abelJacobi k y₀` at the centre of `R`, a point of `J(k)`. Then the sums
`∑ n_R α(R)` over degree-zero divisors identify `Pic⁰(L)` with `J(k)`: they vanish on principal
divisors, a degree-zero divisor with sum zero is principal, and every point of `J(k)` is such a sum.

For the classical comparison with the Picard variety see Milne, *Jacobian Varieties*,
§2 and Proposition 6.1. Here vanishing on principal divisors follows from the trace.
For the other two assertions, compare the given Albanese with the reduced Picard variety.
The comparison is surjective since its image contains all point differences. This gives
an isogeny by equality of dimensions. Division by an exponent of its kernel yields
Jacobi inversion. -/
theorem JacobianData.abel_jacobi {E k L : Type} [Field E] [Algebra K E] [Field k] [Algebra K k]
    [IsAlgClosed k] [Field L] [Algebra k L] [Algebra (k ⊗[K] E) L]
    [IsScalarTower k (k ⊗[K] E) L] [IsFractionRing (k ⊗[K] E) L] {X : SmoothProjCurve K}
    (𝒥 : JacobianData K X) (η : spec K E ⟶ X.toOver) (hflat : Flat η.left)
    (hmono : Mono η.left) (hL : TauCeti.IsFunctionField k L) (y₀ : X.Point k) :
    let α := fun R : TauCeti.Place k L ↦
      abelValue (ofTC 𝒥.J) (𝒥.abelJacobi k y₀) (AlgHom.id K k) (tensorCentre η hL R)
    (∀ f : Lˣ, abelSum α (TauCeti.Divisor.principal hL f) = 0) ∧
    (∀ D : TauCeti.Divisor k L, TauCeti.Divisor.degree D = 0 → abelSum α D = 0 →
      ∃ f : Lˣ, TauCeti.Divisor.principal hL f = D) ∧
    ∀ a : (ofTC 𝒥.J).Point k, ∃ D : TauCeti.Divisor k L,
      TauCeti.Divisor.degree D = 0 ∧ abelSum α D = a := by
  let Y := X.baseChangeModel k
  have : IsIntegral Y.toOver.left :=
    GeometricallyIntegral.isIntegral_of_subsingleton Y.toOver.hom
  have : AlgebraicGeometry.IsNoetherian Y.toOver.left := Y.toOver.hom.noetherian_dom
  let reg (z : Y.toSFT.X) : IsRegularLocalRing (Y.toSFT.X.Os z) :=
    (Y.toOver.hom.smoothAt z).isRegularLocalRing
  have hd : Order.krullDim (X.sftBaseChange k).X = 1 := by
    change Order.krullDim Y.toOver.left = 1
    rw [← Scheme.topologicalKrullDim_eq]
    exact Y.dim_eq_one
  obtain ⟨e, t, he, ht, hy⟩ := exists_centre_model hL X η hflat hmono
  have : IsIntegral (X.sftBaseChange k).X := inferInstanceAs (IsIntegral Y.toOver.left)
  have : AlgebraicGeometry.IsNoetherian (X.sftBaseChange k).X :=
    inferInstanceAs (AlgebraicGeometry.IsNoetherian Y.toOver.left)
  obtain ⟨D, P, hp, hc, r, B, f, d, hd', hbound, u, hu⟩ :=
    SmoothProjCurve.exists_picardSections_of_jacobian 𝒥 y₀ reg
  let c := SFT.Cart.id (X.sftBaseChange k)
  let s : (Sp k).pt k := ⟨𝟙 _⟩
  obtain ⟨φ, hφ, hker, hsurj⟩ :=
    SmoothProjCurve.geometric_divisor_classes (s := s) hL r hd c reg hd.le e t he ht
  let α := fun R : TauCeti.Place k L ↦
    abelValue (ofTC 𝒥.J) (𝒥.abelJacobi k y₀) (AlgHom.id K k) (tensorCentre η hL R)
  let j := (r.onField c).comp d
  have hj : Function.Injective j := (r.onField_injective c).comp hd'
  have hval (R : TauCeti.Place k L) : j (f (α R)) = φ (Finsupp.single R 1) - u := by
    rw [hφ]
    exact hu _ (e R) (hy R)
  refine ⟨abelSum_abelValue_principal 𝒥.J (𝒥.abelJacobi k y₀) η hL,
    abelSum_classes_of_bounded_ker hL α f j hj φ u hval hker ?_ ?_⟩
  · intro a
    obtain ⟨E, hE, h⟩ := hsurj (Sec.toPt (d a))
    refine ⟨E, hE, h.trans ?_⟩
    change r.onField c (Sec.toPt.symm (Sec.toPt (d a))) = _
    rw [AddEquiv.symm_apply_apply]
    rfl
  · intro hf
    obtain ⟨n, hn, hker⟩ := hbound hf
    refine ⟨n, ?_, hker⟩
    intro x
    let i := baseChangeAbVarPointEquiv (E := k) (L := k) 𝒥.J
    obtain ⟨y, hy⟩ := Standard.nsmul_surjective (ofTC (𝒥.J.baseChange k))
      (Nat.pos_of_ne_zero hn) (i x)
    refine ⟨i.symm y, i.injective ?_⟩
    rw [map_nsmul, AddEquiv.apply_symm_apply]
    exact hy

/-! ### The Galois action on Abel–Jacobi values -/

/-- A map on places that is equivariant up to a constant `c` gives Abel sums that are equivariant
up to `deg D • c`, when all places have degree one. -/
theorem abelSum_transport_add {k F : Type} {B : Type*} [Field k] [Field F] [Algebra k F]
    [AddCommGroup B]
    (σ : k ≃+* k) (τ : F ≃+* F) (h : ∀ c, τ (algebraMap k F c) = algebraMap k F (σ c))
    (hdeg : ∀ R : TauCeti.Place k F, R.degree = 1) (α : TauCeti.Place k F → B) (s : B →+ B)
    (c : B) (hα : ∀ R, α (TauCeti.Place.equivOfRingEquiv σ τ h R) = s (α R) + c)
    (D : TauCeti.Divisor k F) :
    abelSum α (transport σ τ h D) = s (abelSum α D) + TauCeti.Divisor.degree D • c := by
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add D E hD hE =>
    simp only [map_add, hD, hE, add_smul]
    abel
  | single P n =>
    rw [transport_single, abelSum_single, abelSum_single, hα, TauCeti.Divisor.degree_single,
      hdeg, Nat.cast_one, mul_one, smul_add, map_zsmul]

section AbelValue

open scoped CategoryTheory.MonObj

variable {k : Type} [Field k] [Algebra K k] {X : SmoothProjCurve K}


/-- A point of `X_k` along `i : k → k` is the point along the identity, moved by the projection
`X_k → X_k` over `Spec i`. -/
theorem baseChangePoint_eq_comp_baseChangeProj (i : k →ₐ[K] k) (w : SAV.spec K k ⟶ X.toOver) :
    baseChangePoint i w =
      baseChangePoint (AlgHom.id K k) w ≫ SmoothProjCurve.baseChangeProj X.toOver i := by
  apply Limits.pullback.hom_ext
  · simp only [baseChangePoint, SmoothProjCurve.baseChangeProj, Limits.pullback.map,
      Category.assoc, Limits.pullback.lift_fst, Category.comp_id]
  · simp only [baseChangePoint, SmoothProjCurve.baseChangeProj, Limits.pullback.map,
      Category.assoc, Limits.pullback.lift_snd, Limits.pullback.lift_snd_assoc, SAV.specMap_id,
      Over.id_left]
    rfl

/-- The Abel–Jacobi value at `w` along `i : k → k`, based at `q`, is the one along the identity,
based at the image `i(q)` of `q` (`abelJacobi_baseChange`). -/
theorem abelValue_abelJacobi_baseChange (𝒥 : X.AbelJacobiSystem) (i : k →ₐ[K] k)
    (q w : SAV.spec K k ⟶ X.toOver) :
    abelValue (ofTC 𝒥.J) (𝒥.abelJacobi k (X.rationalPointOfSpec q)) i w =
      abelValue (ofTC 𝒥.J) (𝒥.abelJacobi k (X.rationalPointOfSpec (SAV.specMap i ≫ q)))
        (AlgHom.id K k) w := by
  have hy : (X.rationalPointOfSpec (SAV.specMap i ≫ q)).left ≫
      SmoothProjCurve.baseChangeProj X.toOver i =
        AlgebraicGeometry.Spec.map (CommRingCat.ofHom i.toRingHom) ≫
          (X.rationalPointOfSpec q).left := by
    rw [SmoothProjCurve.rationalPointOfSpec_left, SmoothProjCurve.rationalPointOfSpec_left,
      ← baseChangePoint_eq_comp_baseChangeProj]
    apply Limits.pullback.hom_ext
    · simp only [baseChangePoint, Category.assoc, Limits.pullback.lift_fst, Over.comp_left]
      rfl
    · simp only [baseChangePoint, Category.assoc, Limits.pullback.lift_snd, SAV.specMap_id,
        Over.id_left]
      rfl
  have h := 𝒥.abelJacobi_baseChange k k i _ _ hy
  apply congrArg Additive.ofMul
  ext1
  simp only [baseChangeValue, Over.homMk_left]
  rw [baseChangePoint_eq_comp_baseChangeProj, Category.assoc]
  exact congrArg (baseChangePoint (AlgHom.id K k) w ≫ ·) h

/-- The underlying morphism of the image in `J(k)` of a `k`-point of `J_k`. -/
theorem baseChangeAbVarPointEquiv_symm_left (J : TauCeti.AlgebraicGeometry.AbelianVariety K)
    (x : (ofTC (J.baseChange k)).Point k) :
    (Additive.toMul ((baseChangeAbVarPointEquiv (E := k) (L := k) J).symm x)).left =
      (Additive.toMul x).left ≫ Limits.pullback.fst J.toOver.hom (SAV.spec K k).hom := by
  change 𝟙 _ ≫ ((Additive.toMul x).left ≫ Limits.pullback.fst J.toOver.hom (SAV.spec K k).hom) = _
  rw [Category.id_comp]

/-- The identification of the `k`-points of `J_k` with `J(k)` carries quotients to
differences. -/
theorem baseChangeAbVarPointEquiv_symm_div (J : TauCeti.AlgebraicGeometry.AbelianVariety K)
    (a b : SAV.spec k k ⟶ (J.baseChange k).toOver) :
    (baseChangeAbVarPointEquiv (E := k) (L := k) J).symm (Additive.ofMul (a / b)) =
      (baseChangeAbVarPointEquiv (E := k) (L := k) J).symm (Additive.ofMul a) -
        (baseChangeAbVarPointEquiv (E := k) (L := k) J).symm (Additive.ofMul b) := by
  refine Eq.trans ?_ (map_sub (baseChangeAbVarPointEquiv (E := k) (L := k) J).symm _ _)
  rfl

/-- Changing the base point from `q₀` to `q₁` translates Abel–Jacobi values by the value at
`q₁` (`abelJacobi_translate`). -/
theorem abelValue_abelJacobi_translate (𝒥 : X.AbelJacobiSystem)
    (q₀ q₁ w : SAV.spec K k ⟶ X.toOver) :
    abelValue (ofTC 𝒥.J) (𝒥.abelJacobi k (X.rationalPointOfSpec q₁)) (AlgHom.id K k) w =
      abelValue (ofTC 𝒥.J) (𝒥.abelJacobi k (X.rationalPointOfSpec q₀)) (AlgHom.id K k) w -
        abelValue (ofTC 𝒥.J) (𝒥.abelJacobi k (X.rationalPointOfSpec q₀)) (AlgHom.id K k) q₁ := by
  have key : CartesianMonoidalCategory.toUnit (SAV.spec k k) ≫ X.rationalPointOfSpec w ≫
        𝒥.abelJacobi k (X.rationalPointOfSpec q₁) =
      (CartesianMonoidalCategory.toUnit (SAV.spec k k) ≫ X.rationalPointOfSpec w ≫
        𝒥.abelJacobi k (X.rationalPointOfSpec q₀)) /
      (CartesianMonoidalCategory.toUnit (SAV.spec k k) ≫ X.rationalPointOfSpec q₁ ≫
        𝒥.abelJacobi k (X.rationalPointOfSpec q₀)) := by
    rw [𝒥.abelJacobi_translate k (X.rationalPointOfSpec q₀) (X.rationalPointOfSpec q₁),
      GrpObj.comp_div, GrpObj.comp_div, CartesianMonoidalCategory.comp_toUnit_assoc,
      CartesianMonoidalCategory.comp_toUnit_assoc]
  refine ((abelValue_id_eq 𝒥.J _ w).trans ?_).trans
    (congrArg₂ (· - ·) (abelValue_id_eq 𝒥.J _ w) (abelValue_id_eq 𝒥.J _ q₁)).symm
  exact (congrArg (fun p ↦ (baseChangeAbVarPointEquiv (E := k) (L := k) 𝒥.J).symm
    (Additive.ofMul p)) key).trans (baseChangeAbVarPointEquiv_symm_div 𝒥.J _ _)

/-- **Galois action on Abel–Jacobi values**: for `σ ∈ Aut(k/K)`, the value at `σ(z)` is `σ` of
the value at `z`, translated by the value at `σ(q)` of the base point `q`. -/
theorem abelValue_specMap (𝒥 : X.AbelJacobiSystem) (σ : k ≃ₐ[K] k)
    (q z : SAV.spec K k ⟶ X.toOver) :
    abelValue (ofTC 𝒥.J) (𝒥.abelJacobi k (X.rationalPointOfSpec q)) (AlgHom.id K k)
        (SAV.specMap σ.toAlgHom ≫ z) =
      (ofTC 𝒥.J).map σ.toAlgHom
          (abelValue (ofTC 𝒥.J) (𝒥.abelJacobi k (X.rationalPointOfSpec q)) (AlgHom.id K k) z) +
        abelValue (ofTC 𝒥.J) (𝒥.abelJacobi k (X.rationalPointOfSpec q)) (AlgHom.id K k)
          (SAV.specMap σ.toAlgHom ≫ q) := by
  have h₁ := map_abelValue (ofTC 𝒥.J) (𝒥.abelJacobi k (X.rationalPointOfSpec q))
    (AlgHom.id K k) σ.toAlgHom σ.toAlgHom (AlgHom.comp_id _) z
  have h₂ := abelValue_abelJacobi_baseChange 𝒥 σ.toAlgHom q (SAV.specMap σ.toAlgHom ≫ z)
  have h₃ := abelValue_abelJacobi_translate 𝒥 q (SAV.specMap σ.toAlgHom ≫ q)
    (SAV.specMap σ.toAlgHom ≫ z)
  exact sub_eq_iff_eq_add.mp (h₁.trans (h₂.trans h₃)).symm

end AbelValue

end SectionConjecture
