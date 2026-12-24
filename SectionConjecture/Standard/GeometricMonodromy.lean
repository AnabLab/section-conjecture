import SectionConjecture.Standard.KummerDivisors
import SectionConjecture.Standard.KummerFixing
import SectionConjecture.Standard.KummerCharacters
import SectionConjecture.Standard.GeometricBase
import SectionConjecture.Standard.AbelJacobiSystem
import SectionConjecture.Standard.JacobianUnique
import SectionConjecture.Foundations.CurveJacobian

/-!
# The monodromy of `[p^n]` on the geometric curve

An input of `Standard.exists_surjective_geometricPi1_torsion`
(`Standard/GeometricAbelianization.lean`): a surjective `G_K`-equivariant homomorphism
`ψ : Δ_X → J_X(K̄)[m]` with open kernel, `m = p^n`. Let `L = F K̄ ⊆ Ω` (`geomField`) be the
function field of the geometric curve, the fraction field of `K̄ ⊗_K F`. The map is the dual of the
Kummer characters, through the Weil pairing:

* `exists_kummerCharacter` (proved): `a ↦ (δ ↦ δ(a^{1/m}) / a^{1/m})` is an injective,
  Galois-equivariant homomorphism from the Kummer group `{a ∈ Lˣ : div a ∈ m · Div(L)} / (Lˣ)^m`
  (`KummerGroup`) to the characters `Δ_X → μ_m` with open kernel. These are the characters
  `KummerFixing.kummerChar` of `Gal(Ω/L)`, read on `Δ_X`: they vanish on the inertia by the
  ramification criterion `kummerChar_eq_one_of_mem_inertiaKernel`, the argument of
  `KummerCharacters.ker_toDelta_le_iff` at an arbitrary root.
* `exists_abelIso_transport` (proved): Abel data `Pic⁰(L) ≅ J_X(K̄)` whose Abel sums of degree-zero
  divisors commute with `G_K`, acting on `L` as `σ ⊗ 1`. It is the Abel–Jacobi map of a coherent
  system (`exists_abelJacobiSystem`), carried to `J_X` along `nonempty_iso_jacobianData`, as in
  `nonempty_galoisAbelData`. Through it `AbelIso.kummerHom` identifies the Kummer group with
  `J_X(K̄)[m]` equivariantly (`AbelIso.kummerHom_transport`), and `AbelIso.weilPairing` is an
  equivariant pairing on `J_X(K̄)[m]`, nondegenerate by `WeilPairing.weilPairing_nondegenerate`.
* `exists_surjective_of_kummer_weil` (proved): the duality. `ψ(δ)` is the point whose Weil pairing
  with `b` is the Kummer character of `b` at `δ`. It is onto because the Kummer characters, as
  many as the points of `J_X(K̄)[m]`, factor through `Δ_X / ker ψ`.
-/

namespace SectionConjecture.Standard

open TauCeti TauCeti.Divisor SAV CategoryTheory
open SectionConjecture.WeilPairing SectionConjecture.AbelKummer
open scoped TensorProduct

noncomputable section

section AbelTransport

variable {k L : Type} [Field k] [Field L] [Algebra k L] {hL : IsFunctionField k L}
  {A B : Type*} [AddCommGroup A] [AddCommGroup B]

/-- Abel sums commute with an additive map applied to the Abel values. -/
theorem abelSum_comp (f : A →+ B) (α : TauCeti.Place k L → A) (D : TauCeti.Divisor k L) :
    abelSum (fun R ↦ f (α R)) D = f (abelSum α D) := by
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add D E hD hE => simp only [map_add, hD, hE]
  | single P n => rw [abelSum_single, abelSum_single, map_zsmul]

/-- `abelSum_comp` for an additive equivalence. -/
theorem abelSum_equiv (f : A ≃+ B) (α : TauCeti.Place k L → A) (D : TauCeti.Divisor k L) :
    abelSum (fun R ↦ f (α R)) D = f (abelSum α D) :=
  abelSum_comp f.toAddMonoidHom α D

/-- Abel data carried along an additive equivalence `A ≃+ B`. -/
def AbelIso.mapEquiv (ab : AbelIso hL A) (f : A ≃+ B) : AbelIso hL B where
  α R := f (ab.α R)
  abelSum_principal g := by
    rw [abelSum_equiv, ab.abelSum_principal, map_zero]
  exists_principal D hD h := by
    rw [abelSum_equiv] at h
    exact ab.exists_principal D hD (f.map_eq_zero_iff.mp h)
  exists_abelSum b := by
    obtain ⟨D, hD, h⟩ := ab.exists_abelSum (f.symm b)
    exact ⟨D, hD, by rw [abelSum_equiv, h, f.apply_symm_apply]⟩

/-- The Abel sums of `ab.mapEquiv f` are the images under `f` of those of `ab`. -/
theorem AbelIso.abelSum_mapEquiv (ab : AbelIso hL A) (f : A ≃+ B) (D : TauCeti.Divisor k L) :
    abelSum (ab.mapEquiv f).α D = f (abelSum ab.α D) :=
  abelSum_equiv f ab.α D

end AbelTransport

section PointEquiv

open TauCeti.AlgebraicGeometry AbelianVariety

variable {K : Type} [Field K] {A B : TauCeti.AlgebraicGeometry.AbelianVariety K}

/-- A homomorphism `f : A → B`, as a morphism between the schemes of `ofTC A` and `ofTC B`. -/
abbrev schHom (f : A ⟶ B) : (ofTC A).sch ⟶ (ofTC B).sch :=
  Hom.toOverHom f

instance (f : A ⟶ B) : IsMonHom (schHom f) :=
  inferInstanceAs (IsMonHom (Hom.toOverHom f))

/-- `schHom e.inv` is a left inverse of `schHom e.hom`. -/
theorem schHom_comp_inv (e : A ≅ B) : schHom e.hom ≫ schHom e.inv = 𝟙 (ofTC A).sch := by
  change Hom.toOverHom e.hom ≫ Hom.toOverHom e.inv = 𝟙 A.toOver
  rw [← Hom.toOverHom_comp, e.hom_inv_id, Hom.toOverHom_id]

/-- `schHom e.inv` is a right inverse of `schHom e.hom`. -/
theorem schHom_inv_comp (e : A ≅ B) : schHom e.inv ≫ schHom e.hom = 𝟙 (ofTC B).sch := by
  change Hom.toOverHom e.inv ≫ Hom.toOverHom e.hom = 𝟙 B.toOver
  rw [← Hom.toOverHom_comp, e.inv_hom_id, Hom.toOverHom_id]

/-- The points of isomorphic abelian varieties. -/
def pointEquivOfIso (e : A ≅ B) (R : Type) [CommRing R] [Algebra K R] :
    (ofTC A).Point R ≃+ (ofTC B).Point R where
  toFun x := Additive.ofMul
    (Additive.toMul (x : Additive (SAV.spec K R ⟶ (ofTC A).sch)) ≫ schHom e.hom)
  invFun x := Additive.ofMul
    (Additive.toMul (x : Additive (SAV.spec K R ⟶ (ofTC B).sch)) ≫ schHom e.inv)
  left_inv x := by
    change Additive.ofMul ((Additive.toMul (x : Additive (SAV.spec K R ⟶ (ofTC A).sch)) ≫
      schHom e.hom) ≫ schHom e.inv) = x
    rw [Category.assoc, schHom_comp_inv, Category.comp_id]
    rfl
  right_inv x := by
    change Additive.ofMul ((Additive.toMul (x : Additive (SAV.spec K R ⟶ (ofTC B).sch)) ≫
      schHom e.inv) ≫ schHom e.hom) = x
    rw [Category.assoc, schHom_inv_comp, Category.comp_id]
    rfl
  map_add' x y := MonObj.mul_comp (Additive.toMul (x : Additive (SAV.spec K R ⟶ (ofTC A).sch)))
    (Additive.toMul (y : Additive (SAV.spec K R ⟶ (ofTC A).sch))) (schHom e.hom)

/-- The points of isomorphic abelian varieties correspond compatibly with base change. -/
theorem pointEquivOfIso_map (e : A ≅ B) {R S : Type} [CommRing R] [Algebra K R] [CommRing S]
    [Algebra K S] (f : R →ₐ[K] S) (x : (ofTC A).Point R) :
    pointEquivOfIso e S ((ofTC A).map f x) = (ofTC B).map f (pointEquivOfIso e R x) :=
  congrArg Additive.ofMul (Category.assoc (SAV.specMap f)
    (Additive.toMul (x : Additive (SAV.spec K R ⟶ (ofTC A).sch))) (schHom e.hom))

end PointEquiv

section Galois

variable {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]

/-- Galois-equivariant Abel data for the Jacobian on `L = Frac(K̄ ⊗_K F)`: Abel data identifying
`Pic⁰(L)` with `J_X(K̄)` whose Abel sums of degree-zero divisors commute with `σ ∈ G_K`, acting on
`L` as `σ ⊗ 1` (`extendConstants`). -/
theorem exists_abelIso_transport (hF : IsCurveFunctionField K F) (L : Type) [Field L]
    [Algebra (Kbar K F) L] [Algebra (Kbar K F ⊗[K] F) L]
    [IsScalarTower (Kbar K F) (Kbar K F ⊗[K] F) L] [IsFractionRing (Kbar K F ⊗[K] F) L]
    (hL : IsFunctionField (Kbar K F) L) :
    ∃ ab : AbelIso hL (hF.jacobian.Point (Kbar K F)),
      ∀ (σ : Gal(Kbar K F / K)) (D : TauCeti.Divisor (Kbar K F) L), degree D = 0 →
        abelSum ab.α (transport σ.toRingEquiv
            (ConstantExtension.extendConstants (E := F) (L := L) σ)
            (ConstantExtension.extendConstants_algebraMap_const σ) D) =
          hF.jacobian.map σ.toAlgHom (abelSum ab.α D) := by
  have : IsAlgClosed (Kbar K F) := IsAlgClosure.isAlgClosed K
  obtain ⟨𝒥⟩ := hF.model.exists_abelJacobiSystem
  obtain ⟨e⟩ := nonempty_iso_jacobianData (Iso.refl hF.model.toOver) 𝒥.toJacobianData
    hF.model.jacobianData
  obtain ⟨R₀⟩ := TauCeti.Place.nonempty hL
  let q₀ := ConstantExtension.tensorCentre hF.toModel hL R₀
  let α := fun R : TauCeti.Place (Kbar K F) L ↦ abelValue (ofTC 𝒥.J)
    (𝒥.abelJacobi (Kbar K F) (hF.model.rationalPointOfSpec q₀)) (AlgHom.id K (Kbar K F))
    (ConstantExtension.tensorCentre hF.toModel hL R)
  obtain ⟨h₁, h₂, h₃⟩ := 𝒥.toJacobianData.abel_jacobi hF.toModel hF.flat_toModel
    hF.mono_toModel hL (hF.model.rationalPointOfSpec q₀)
  let ab₀ : AbelIso hL ((ofTC 𝒥.J).Point (Kbar K F)) := ⟨α, h₁, h₂, h₃⟩
  let f : (ofTC 𝒥.J).Point (Kbar K F) ≃+ hF.jacobian.Point (Kbar K F) :=
    pointEquivOfIso e (Kbar K F)
  have hf (x : (ofTC 𝒥.J).Point (Kbar K F)) (σ : Gal(Kbar K F / K)) :
      f ((ofTC 𝒥.J).map σ.toAlgHom x) = hF.jacobian.map σ.toAlgHom (f x) :=
    pointEquivOfIso_map e σ.toAlgHom x
  refine ⟨ab₀.mapEquiv f, fun σ D hD ↦ ?_⟩
  have hα (R : TauCeti.Place (Kbar K F) L) :
      α (TauCeti.Place.equivOfRingEquiv σ.toRingEquiv
        (ConstantExtension.extendConstants (E := F) (L := L) σ)
        (ConstantExtension.extendConstants_algebraMap_const σ) R) =
      (ofTC 𝒥.J).map σ.toAlgHom (α R) + abelValue (ofTC 𝒥.J)
        (𝒥.abelJacobi (Kbar K F) (hF.model.rationalPointOfSpec q₀)) (AlgHom.id K (Kbar K F))
        (SAV.specMap σ.toAlgHom ≫ q₀) :=
    (congrArg (abelValue (ofTC 𝒥.J) (𝒥.abelJacobi (Kbar K F)
      (hF.model.rationalPointOfSpec q₀)) (AlgHom.id K (Kbar K F)))
      (ConstantExtension.tensorCentre_transport hF.toModel hL σ R)).trans
      (abelValue_specMap 𝒥 σ q₀ _)
  rw [AbelIso.abelSum_mapEquiv, AbelIso.abelSum_mapEquiv]
  change f (abelSum α _) = hF.jacobian.map σ.toAlgHom (f (abelSum α D))
  rw [abelSum_transport_add _ _ _
    (fun R ↦ R.degree_eq_one_of_isAlgClosed_of_isFunctionField hL) α _ _ hα D, hD, zero_smul,
    add_zero, hf]

end Galois

section KummerTransport

variable {k L : Type} [Field k] [Field L] [Algebra k L] {hL : IsFunctionField k L} {m : ℕ}

/-- A semilinear automorphism of `L` preserves the units with divisor divisible by `m`. -/
theorem map_mem_divisibleUnits (σ : k ≃+* k) (τ : L ≃+* L)
    (h : ∀ c, τ (algebraMap k L c) = algebraMap k L (σ c)) {a : Lˣ}
    (ha : a ∈ divisibleUnits hL m) : Units.map (τ : L →* L) a ∈ divisibleUnits hL m := by
  intro R
  rw [← transport_principal σ τ h, coeff_transport]
  exact ha _

/-- `div a / m` has degree zero. -/
theorem degree_divisorQuot (hm : m ≠ 0) (a : divisibleUnits hL m) :
    degree (divisorQuot a) = 0 := by
  have h1 := degree_principal hL (a : Lˣ)
  rw [← zsmul_divisorQuot, degree_zsmul] at h1
  exact (mul_eq_zero.mp h1).resolve_left (by exact_mod_cast hm)

/-- `div (τ a) / m` is the transport of `div a / m`. -/
theorem divisorQuot_transport (σ : k ≃+* k) (τ : L ≃+* L)
    (h : ∀ c, τ (algebraMap k L c) = algebraMap k L (σ c)) (hm : m ≠ 0)
    {a b : divisibleUnits hL m} (hab : (b : Lˣ) = Units.map (τ : L →* L) a) :
    divisorQuot b = transport σ τ h (divisorQuot a) :=
  eq_of_zsmul_eq hm (by
    rw [zsmul_divisorQuot, ← map_zsmul, zsmul_divisorQuot, transport_principal, hab])

/-- The map `a ↦ ∑ (div a / m)` commutes with a semilinear automorphism under which the Abel
sums of degree-zero divisors are equivariant. -/
theorem AbelIso.kummerHom_transport [IsAlgClosed k] {A : Type*} [AddCommGroup A]
    (ab : AbelIso hL A) (σ : k ≃+* k) (τ : L ≃+* L)
    (h : ∀ c, τ (algebraMap k L c) = algebraMap k L (σ c)) (s : A →+ A)
    (hs : ∀ D, degree D = 0 → abelSum ab.α (transport σ τ h D) = s (abelSum ab.α D))
    (hm : m ≠ 0) {a b : divisibleUnits hL m} (hab : (b : Lˣ) = Units.map (τ : L →* L) a) :
    ((Multiplicative.toAdd (ab.kummerHom hm b) : AddSubgroup.torsionBy A (m : ℤ)) : A) =
      s (Multiplicative.toAdd (ab.kummerHom hm a) : AddSubgroup.torsionBy A (m : ℤ)) := by
  change abelSum ab.α (divisorQuot b) = s (abelSum ab.α (divisorQuot a))
  rw [divisorQuot_transport σ τ h hm hab, hs _ (degree_divisorQuot hm a)]

end KummerTransport

section KummerCharacter

open IntermediateField
open GeometricTower (base constants_mem fixing_base base_eq_adjoin)

variable {K F : Type} [Field K] [Field F] [Algebra K F]

variable (K F) in
/-- The compositum `F K̄ ⊆ Ω` as an extension of `K̄`, the function field of `X_{K̄}`. Its carrier
is that of `GeometricTower.base`, the same field as an extension of `F`. -/
def geomField : IntermediateField (Kbar K F) (Ω F) :=
  (base K F).toSubfield.toIntermediateField fun a ↦ constants_mem K F a

variable (K F) in
/-- `geomField` and `GeometricTower.base` are the same subfield of `Ω`. -/
def geomFieldEquiv : geomField K F ≃+* base K F where
  toFun x := ⟨x.1, x.2⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

variable (K F) in
theorem geomField_eq_adjoin [CharZero F] :
    geomField K F = adjoin (Kbar K F) (Set.range (IsScalarTower.toAlgHom K F (Ω F))) := by
  apply IntermediateField.toSubfield_injective
  change (base K F).toSubfield = _
  have hk : Set.range (algebraMap (Kbar K F) (Ω F)) = (Kbar K F : Set (Ω F)) := by
    ext x
    exact ⟨fun ⟨c, hc⟩ ↦ hc ▸ c.property, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩
  rw [base_eq_adjoin, adjoin_toSubfield, adjoin_toSubfield, hk, Set.union_comm]
  rfl

variable (K F) in
/-- `c ⊗ x ↦ c x`, from `K̄ ⊗_K F` onto `F K̄`. -/
def geomTensor : Kbar K F ⊗[K] F →ₐ[Kbar K F] geomField K F := by
  have : IsScalarTower K (Kbar K F) (geomField K F) := .of_algebraMap_eq fun a ↦
    Subtype.ext (IsScalarTower.algebraMap_apply K (Kbar K F) (Ω F) a)
  let f : F →ₐ[K] geomField K F := (IsScalarTower.toAlgHom K F (Ω F)).codRestrict
    ((geomField K F).toSubalgebra.restrictScalars K) fun x ↦ (base K F).algebraMap_mem x
  exact Algebra.TensorProduct.lift (Algebra.ofId (Kbar K F) (geomField K F)) f
    (fun _ _ ↦ mul_comm _ _)

variable (K F) in
theorem coe_geomTensor_tmul (c : Kbar K F) (x : F) :
    (geomTensor K F (c ⊗ₜ[K] x) : Ω F) = c * algebraMap F (Ω F) x := by
  rfl

instance : Algebra (Kbar K F ⊗[K] F) (geomField K F) := (geomTensor K F).toAlgebra

instance : IsScalarTower (Kbar K F) (Kbar K F ⊗[K] F) (geomField K F) :=
  IsScalarTower.of_algebraMap_eq (R := Kbar K F) (S := Kbar K F ⊗[K] F) (A := geomField K F)
    fun _ ↦ ((geomTensor K F).commutes _).symm

variable (K F) in
/-- `F K̄` is the fraction field of `K̄ ⊗_K F`. -/
theorem isFractionRing_geomField [CharZero K] (hF : IsCurveFunctionField K F) :
    IsFractionRing (Kbar K F ⊗[K] F) (geomField K F) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  exact ConstantExtension.isFractionRing_tensor_of_adjoin hF (IsScalarTower.toAlgHom K F (Ω F))
    (geomField K F) (geomField_eq_adjoin K F) (geomTensor K F) fun x ↦ by
      rw [coe_geomTensor_tmul]
      simp

/-- `K̄ ⊗_K F` is a field, so `geomTensor` is onto `F K̄`. -/
theorem geomTensor_surjective [CharZero K] (hF : IsCurveFunctionField K F) :
    Function.Surjective (geomTensor K F) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have : IsDomain (Kbar K F ⊗[K] F) := ConstantExtension.tensor_domain (Kbar K F) hF
  let : Field (Kbar K F ⊗[K] F) := (Algebra.TensorProduct.isField_of_isAlgebraic K (Kbar K F) F
    (Or.inl (inferInstance : Algebra.IsAlgebraic K (Kbar K F)))).toField
  have hle : geomField K F ≤ ((geomField K F).val.comp (geomTensor K F)).fieldRange := by
    refine (geomField_eq_adjoin K F).le.trans (IntermediateField.adjoin_le_iff.mpr ?_)
    rintro _ ⟨x, rfl⟩
    exact ⟨1 ⊗ₜ[K] x, (coe_geomTensor_tmul K F 1 x).trans (by simp)⟩
  intro x
  obtain ⟨z, hz⟩ := hle x.property
  exact ⟨z, Subtype.ext hz⟩

variable (K F) in
theorem mem_kbar_of_pow_eq_one {m : ℕ} (hm : m ≠ 0) {ζ : Ω F} (hζ : ζ ^ m = 1) :
    ζ ∈ Kbar K F :=
  mem_algebraicClosure_iff'.mpr
    (IsIntegral.of_pow (Nat.pos_of_ne_zero hm) (by rw [hζ]; exact isIntegral_one))

variable (K) in
/-- `μ_m(Ω) ⊆ K̄ ⊆ F K̄`. -/
theorem mem_base_of_pow_eq_one {m : ℕ} (hm : m ≠ 0) (ζ : Ω F) (hζ : ζ ^ m = 1) :
    ζ ∈ base K F :=
  constants_mem K F ⟨ζ, mem_kbar_of_pow_eq_one K F hm hζ⟩

theorem roots_ext {m : ℕ} {x y : rootsOfUnity m (Kbar K F)}
    (h : (((x : (Kbar K F)ˣ) : Kbar K F) : Ω F) = (((y : (Kbar K F)ˣ) : Kbar K F) : Ω F)) :
    x = y :=
  Subtype.ext (Units.ext (Subtype.ext h))

variable (K) in
/-- A character with values in `μ_m(Ω) = μ_m(K̄)`, read in `K̄`. -/
def toKbarRoots {G : Type*} [Group G] {m : ℕ} [NeZero m] (χ : G →* (Ω F)ˣ)
    (hχ : ∀ g, χ g ^ m = 1) : G →* rootsOfUnity m (Kbar K F) where
  toFun g := rootsOfUnity.mkOfPowEq (⟨(χ g : Ω F), mem_kbar_of_pow_eq_one K F (NeZero.ne m)
    (by rw [← Units.val_pow_eq_pow_val, hχ, Units.val_one])⟩ : Kbar K F)
    (Subtype.ext (show (χ g : Ω F) ^ m = 1 by rw [← Units.val_pow_eq_pow_val, hχ, Units.val_one]))
  map_one' := roots_ext (by
    change ((χ 1 : (Ω F)ˣ) : Ω F) = 1
    rw [map_one, Units.val_one])
  map_mul' g h := roots_ext (by
    change ((χ (g * h) : (Ω F)ˣ) : Ω F) = (χ g : Ω F) * (χ h : Ω F)
    rw [map_mul, Units.val_mul])

theorem coe_toKbarRoots {G : Type*} [Group G] {m : ℕ} [NeZero m] (χ : G →* (Ω F)ˣ)
    (hχ : ∀ g, χ g ^ m = 1) (g : G) :
    ((((toKbarRoots K χ hχ g : rootsOfUnity m (Kbar K F)) : (Kbar K F)ˣ) : Kbar K F) : Ω F) =
      χ g :=
  rfl

variable (K F) in
/-- The Kummer character `σ ↦ σ(a^{1/m}) / a^{1/m}` of `a ∈ (F K̄)ˣ` on `Gal(Ω / F K̄)`, with
values in `μ_m(K̄)` (`KummerFixing.kummerChar`). -/
def geomKummerChar {m : ℕ} [NeZero m] (a : (geomField K F)ˣ) :
    (base K F).fixingSubgroup →* rootsOfUnity m (Kbar K F) :=
  toKbarRoots K (KummerFixing.kummerChar (base K F) (NeZero.ne m)
    (mem_base_of_pow_eq_one K (NeZero.ne m)) (Units.map (geomFieldEquiv K F).toMonoidHom a))
    (KummerFixing.kummerChar_pow_eq_one _)

theorem coe_geomKummerChar {m : ℕ} [NeZero m] (a : (geomField K F)ˣ)
    (σ : (base K F).fixingSubgroup) :
    ((((geomKummerChar K F a σ : rootsOfUnity m (Kbar K F)) : (Kbar K F)ˣ) : Kbar K F) : Ω F) =
      KummerFixing.kummerChar (base K F) (NeZero.ne m) (mem_base_of_pow_eq_one K (NeZero.ne m))
        (Units.map (geomFieldEquiv K F).toMonoidHom a) σ :=
  rfl

theorem geomKummerChar_one {m : ℕ} [NeZero m] :
    geomKummerChar K F (m := m) (1 : (geomField K F)ˣ) = 1 :=
  MonoidHom.ext fun σ ↦ roots_ext (by
    rw [coe_geomKummerChar, map_one, ← KummerFixing.kummerHom_apply, map_one]
    rfl)

theorem geomKummerChar_mul {m : ℕ} [NeZero m] (a b : (geomField K F)ˣ) :
    geomKummerChar K F (m := m) (a * b) = geomKummerChar K F a * geomKummerChar K F b :=
  MonoidHom.ext fun σ ↦ roots_ext (by
    change _ = (KummerFixing.kummerChar (base K F) (NeZero.ne m)
        (mem_base_of_pow_eq_one K (NeZero.ne m)) (Units.map (geomFieldEquiv K F).toMonoidHom a) σ :
          Ω F) *
      (KummerFixing.kummerChar (base K F) (NeZero.ne m) (mem_base_of_pow_eq_one K (NeZero.ne m))
        (Units.map (geomFieldEquiv K F).toMonoidHom b) σ : Ω F)
    rw [coe_geomKummerChar, map_mul (Units.map _) a b, ← KummerFixing.kummerHom_apply,
      ← KummerFixing.kummerHom_apply, ← KummerFixing.kummerHom_apply, map_mul,
      MonoidHom.mul_apply, Units.val_mul])

variable (K F) in
/-- `Gal(Ω / F K̄) → Δ_X`. -/
def toGeomPi1 [CharZero F] : (base K F).fixingSubgroup →* (pi1Res K F).ker :=
  ((QuotientGroup.mk' (inertiaKernel K F)).comp (base K F).fixingSubgroup.subtype).codRestrict _
    fun σ ↦ show res K F σ = 1 from (fixing_base K F).le σ.2

theorem toGeomPi1_surjective [CharZero F] : Function.Surjective (toGeomPi1 K F) := by
  rintro ⟨δ, hδ⟩
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective δ
  exact ⟨⟨g, (fixing_base K F).ge (show g ∈ (res K F).ker from hδ)⟩, rfl⟩

/-- Restricted to `F K̄`, a lift `g ∈ Gal(Ω/F)` of `σ ∈ G_K` is `σ ⊗ 1` (`extendConstants`). -/
theorem extendConstants_geomField [CharZero K] (hF : IsCurveFunctionField K F)
    [IsFractionRing (Kbar K F ⊗[K] F) (geomField K F)] (g : Gal(Ω F / F)) (x : geomField K F) :
    (ConstantExtension.extendConstants (E := F) (L := geomField K F) (res K F g) x : Ω F) =
      g x := by
  obtain ⟨z, rfl⟩ := geomTensor_surjective hF x
  induction z using TensorProduct.inductionOn with
  | tmul c y =>
    have h : ConstantExtension.extendConstants (E := F) (L := geomField K F) (res K F g)
        (geomTensor K F (c ⊗ₜ[K] y)) = geomTensor K F (res K F g c ⊗ₜ[K] y) :=
      (ConstantExtension.extendConstants_algebraMap (E := F) (L := geomField K F) (res K F g)
        (c ⊗ₜ[K] y)).trans (congrArg (geomTensor K F)
          (ConstantExtension.congr_refl_tmul (res K F g) c y))
    rw [h, coe_geomTensor_tmul, coe_geomTensor_tmul, map_mul, res_apply_coe, AlgEquiv.commutes]
  | add z w hz hw => simp only [map_add, AddMemClass.coe_add, hz, hw]

/-- The Kummer extensions of `F K̄` by `m`-th roots of the `a` with `div a ∈ m · Div(F K̄)` are
unramified over `X`: the Kummer character of such an `a` kills the inertia kernel. At every place
of `Ω` over `F/K`, `a` is a unit times an `m`-th power, so inertia fixes each `m`-th root of `a`
(`KummerCharacters.exists_unit_of_dvd`, `KummerCharacters.inertia_apply_root`). -/
theorem kummerChar_eq_one_of_mem_inertiaKernel [CharZero K] (hF : IsCurveFunctionField K F) {m : ℕ}
    (hm : m ≠ 0) (hL : IsFunctionField (Kbar K F) (geomField K F)) {a : (geomField K F)ˣ}
    (ha : a ∈ divisibleUnits hL m) (σ : (base K F).fixingSubgroup)
    (hσ : (σ : Gal(Ω F / F)) ∈ inertiaKernel K F) :
    KummerFixing.kummerChar (base K F) hm (mem_base_of_pow_eq_one K hm)
      (Units.map (geomFieldEquiv K F).toMonoidHom a) σ = 1 := by
  have : NeZero m := ⟨hm⟩
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  let t := IntermediateField.equivOfEq
    ((KummerCharacters.geomB_eq (K := K) (F := F)).trans (geomField_eq_adjoin K F).symm)
  have hdvd := (KummerCharacters.forall_dvd_ord_iff (m := m) t (a : geomField K F)).mp
    fun R ↦ by simpa only [coeff_principal] using ha R
  have hb0 : t.symm (a : geomField K F) ≠ 0 := by simp
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq ((a : geomField K F) : Ω F)
    (Nat.pos_of_ne_zero hm)
  have hαK : α ^ m ∈ IntermediateField.adjoin F (Kbar K F : Set (Ω F)) := by
    rw [hα]
    exact KummerCharacters.mem_geomB_iff.mp (t.symm (a : geomField K F)).2
  have hα0 : α ≠ 0 := by
    rintro rfl
    rw [zero_pow hm] at hα
    exact a.ne_zero (Subtype.ext hα.symm)
  have hfix : ∀ τ ∈ inertiaKernel K F, τ α = α := by
    refine KummerCharacters.fixes_of_inertiaSet fun τ hτ ↦ ?_
    obtain ⟨W, P₀, hW, ρ, hρ, rfl⟩ := hτ
    obtain ⟨c, hc, hc0, hu⟩ :=
      KummerCharacters.exists_unit_of_dvd (KummerCharacters.isCurve_geomB hF) hb0 hdvd hW
    exact KummerCharacters.inertia_apply_root hαK hα0 hc hc0 hW (by rw [hα]; exact hu) ρ hρ
  apply Units.ext
  rw [KummerFixing.coe_kummerChar_apply (a := Units.map (geomFieldEquiv K F).toMonoidHom a) σ hα,
    Units.val_one, hfix _ hσ, div_self hα0]

/-- The Kummer characters of the geometric fundamental group. Let `F/K` be the function field of a
curve `X` over a field of characteristic zero, `F K̄ ⊆ Ω` the function field of `X_{K̄}`
(`geomField`), and `m ≥ 1`. There is an injective homomorphism `Φ` from the Kummer group
`{a ∈ (F K̄)ˣ : div a ∈ m · Div(F K̄)} / ((F K̄)ˣ)^m` to the homomorphisms `Δ_X → μ_m(K̄)` such that
every `Φ a` has open kernel and `Φ(γ · a)(γ δ γ⁻¹) = g (Φ a δ)` for `γ ∈ π₁(X)` with image
`g ∈ G_K`, where `γ · a` is the image of `a` under `g ⊗ 1` (`extendConstants`).

`Φ a δ = δ(α) / α` for `α ∈ Ω` with `α^m = a` (`KummerFixing.kummerChar`), on
`Gal(Ω / F K̄) → Δ_X`; it factors through `Δ_X` by `kummerChar_eq_one_of_mem_inertiaKernel`. -/
theorem exists_kummerCharacter [CharZero K] (hF : IsCurveFunctionField K F) (m : ℕ) (hm : 0 < m)
    [IsFractionRing (Kbar K F ⊗[K] F) (geomField K F)]
    (hL : IsFunctionField (Kbar K F) (geomField K F)) :
    ∃ Φ : KummerGroup hL m →* ((pi1Res K F).ker →* rootsOfUnity m (Kbar K F)),
      Function.Injective Φ ∧ (∀ x, IsOpen ((Φ x).ker : Set (pi1Res K F).ker)) ∧
      ∀ (γ : Pi1 K F) (a b : divisibleUnits hL m),
        (b : (geomField K F)ˣ) = Units.map (ConstantExtension.extendConstants (E := F)
          (L := geomField K F) (pi1Res K F γ) : geomField K F →* geomField K F) a →
        ∀ δ, (((Φ b (MulAut.conjNormal γ δ) : rootsOfUnity m (Kbar K F)) : (Kbar K F)ˣ) :
            Kbar K F) =
          pi1Res K F γ (((Φ a δ : rootsOfUnity m (Kbar K F)) : (Kbar K F)ˣ) : Kbar K F) := by
  classical
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have : NeZero m := ⟨hm.ne'⟩
  have hsurj := toGeomPi1_surjective (K := K) (F := F)
  -- The Kummer characters of divisible `a` vanish on the inertia, so descend to `Δ_X`.
  have hker (a : divisibleUnits hL m) :
      (toGeomPi1 K F).ker ≤ (geomKummerChar K F (m := m) (a : (geomField K F)ˣ)).ker := by
    intro σ hσ
    have hσ' : (σ : Gal(Ω F / F)) ∈ inertiaKernel K F :=
      (QuotientGroup.eq_one_iff (σ : Gal(Ω F / F))).mp (congrArg Subtype.val hσ)
    refine MonoidHom.mem_ker.mpr (roots_ext ?_)
    rw [coe_geomKummerChar, kummerChar_eq_one_of_mem_inertiaKernel hF hm.ne' hL a.2 σ hσ']
    rfl
  let ψ (a : divisibleUnits hL m) : (pi1Res K F).ker →* rootsOfUnity m (Kbar K F) :=
    (toGeomPi1 K F).liftOfRightInverse _ (Function.rightInverse_surjInv hsurj) ⟨_, hker a⟩
  have hψ (a : divisibleUnits hL m) (σ : (base K F).fixingSubgroup) :
      ψ a (toGeomPi1 K F σ) = geomKummerChar K F (a : (geomField K F)ˣ) σ :=
    MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _
  let Φ₀ : divisibleUnits hL m →* ((pi1Res K F).ker →* rootsOfUnity m (Kbar K F)) :=
    { toFun := ψ
      map_one' := MonoidHom.ext fun δ ↦ by
        obtain ⟨σ, rfl⟩ := hsurj δ
        rw [hψ, Subgroup.coe_one, geomKummerChar_one]
        rfl
      map_mul' := fun a b ↦ MonoidHom.ext fun δ ↦ by
        obtain ⟨σ, rfl⟩ := hsurj δ
        rw [MonoidHom.mul_apply, hψ, hψ, hψ, Subgroup.coe_mul, geomKummerChar_mul]
        rfl }
  have hN : ∀ x ∈ (powMonoidHom m : (geomField K F)ˣ →* (geomField K F)ˣ).range.subgroupOf
      (divisibleUnits hL m), Φ₀ x = 1 := by
    intro x hx
    obtain ⟨b, hb⟩ := MonoidHom.mem_range.mp (Subgroup.mem_subgroupOf.mp hx)
    refine MonoidHom.ext fun δ ↦ ?_
    obtain ⟨σ, rfl⟩ := hsurj δ
    change ψ x (toGeomPi1 K F σ) = 1
    rw [hψ]
    refine roots_ext ?_
    rw [coe_geomKummerChar, (KummerFixing.kummerChar_eq_one_iff _).mpr
      ⟨Units.map (geomFieldEquiv K F).toMonoidHom b, by rw [← map_pow, ← hb, powMonoidHom_apply]⟩]
    rfl
  let Φ := QuotientGroup.lift _ Φ₀ hN
  refine ⟨Φ, ?_, fun x ↦ ?_, fun γ a b hab δ ↦ ?_⟩
  · -- `Φ a = 1` means `a ∈ ((F K̄)ˣ)^m` (`KummerFixing.kummerChar_eq_one_iff`).
    rw [injective_iff_map_eq_one]
    intro x hx
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    have h1 : KummerFixing.kummerChar (base K F) hm.ne' (mem_base_of_pow_eq_one K hm.ne')
        (Units.map (geomFieldEquiv K F).toMonoidHom (a : (geomField K F)ˣ)) = 1 := by
      refine MonoidHom.ext fun σ ↦ Units.ext ?_
      have h := congrArg (fun χ : (pi1Res K F).ker →* rootsOfUnity m (Kbar K F) ↦
        ((((χ (toGeomPi1 K F σ) : rootsOfUnity m (Kbar K F)) : (Kbar K F)ˣ) : Kbar K F) : Ω F)) hx
      change ((((ψ a (toGeomPi1 K F σ) : rootsOfUnity m (Kbar K F)) : (Kbar K F)ˣ) :
        Kbar K F) : Ω F) = 1 at h
      rw [hψ, coe_geomKummerChar] at h
      exact h
    obtain ⟨b, hb⟩ := (KummerFixing.kummerChar_eq_one_iff _).mp h1
    refine (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_subgroupOf.mpr
      ⟨Units.map (geomFieldEquiv K F).symm.toMonoidHom b, ?_⟩)
    rw [powMonoidHom_apply, ← map_pow, hb]
    exact Units.ext (Subtype.ext rfl)
  · -- The kernel of `Φ a` contains the image of the open kernel of the Kummer character.
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨O, hO, hOk⟩ := isOpen_induced_iff.mp (KummerFixing.isOpen_ker_kummerChar
      (L := base K F) (hm := hm.ne') (hμ := mem_base_of_pow_eq_one K hm.ne')
      (Units.map (geomFieldEquiv K F).toMonoidHom (a : (geomField K F)ˣ)))
    have h1 : (1 : Gal(Ω F / F)) ∈ O := by
      have h := one_mem (KummerFixing.kummerChar (base K F) hm.ne'
        (mem_base_of_pow_eq_one K hm.ne')
        (Units.map (geomFieldEquiv K F).toMonoidHom (a : (geomField K F)ˣ))).ker
      rw [← SetLike.mem_coe, ← hOk] at h
      exact h
    refine Subgroup.isOpen_of_mem_nhds _ (g := 1) (Filter.mem_of_superset
      (((QuotientGroup.isOpenMap_coe O hO).preimage continuous_subtype_val).mem_nhds
        ⟨1, h1, rfl⟩) ?_)
    rintro δ ⟨g, hg, hgδ⟩
    have hδ := δ.2
    rw [← hgδ] at hδ
    have hgk : g ∈ (base K F).fixingSubgroup :=
      (fixing_base K F).ge (show g ∈ (res K F).ker from hδ)
    have hmem : (⟨g, hgk⟩ : (base K F).fixingSubgroup) ∈ (KummerFixing.kummerChar (base K F)
        hm.ne' (mem_base_of_pow_eq_one K hm.ne')
        (Units.map (geomFieldEquiv K F).toMonoidHom (a : (geomField K F)ˣ))).ker := by
      rw [← SetLike.mem_coe, ← hOk]
      exact hg
    have hδ' : toGeomPi1 K F ⟨g, hgk⟩ = δ := Subtype.ext hgδ
    rw [SetLike.mem_coe, MonoidHom.mem_ker, ← hδ']
    change ψ a (toGeomPi1 K F ⟨g, hgk⟩) = 1
    rw [hψ]
    refine roots_ext ?_
    rw [coe_geomKummerChar, MonoidHom.mem_ker.mp hmem]
    rfl
  · -- `coe_kummerChar_conj` for a lift `g ∈ Gal(Ω/F)` of `γ`, which acts on `F K̄` as `g ⊗ 1`.
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective γ
    obtain ⟨σ, rfl⟩ := hsurj δ
    have hg : ∀ x ∈ base K F, g x ∈ base K F := fun x hx ↦ by
      refine (mem_fixedField_iff _ _).mpr fun τ hτ ↦ ?_
      have h0 := (res K F).normal_ker.conj_mem τ hτ g⁻¹
      rw [inv_inv] at h0
      have h := (mem_fixedField_iff _ _).mp hx _ h0
      calc τ (g x) = g ((g⁻¹ * τ * g) x) := by
            simp only [AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply]
        _ = g x := by rw [h]
    have hσg : g * (σ : Gal(Ω F / F)) * g⁻¹ ∈ (base K F).fixingSubgroup :=
      (fixing_base K F).ge ((res K F).normal_ker.conj_mem _ ((fixing_base K F).le σ.2) g)
    have h1 : MulAut.conjNormal (g : Pi1 K F) (toGeomPi1 K F σ) =
        toGeomPi1 K F ⟨_, hσg⟩ :=
      Subtype.ext (by rw [MulAut.conjNormal_apply]; rfl)
    have hab' : (((Units.map (geomFieldEquiv K F).toMonoidHom (b : (geomField K F)ˣ) :
        (base K F)ˣ) : base K F) : Ω F) = g (((Units.map (geomFieldEquiv K F).toMonoidHom
          (a : (geomField K F)ˣ) : (base K F)ˣ) : base K F) : Ω F) :=
      (congrArg (fun u : (geomField K F)ˣ ↦ ((u : geomField K F) : Ω F)) hab).trans
        (extendConstants_geomField hF g _)
    have h2 (τ : (base K F).fixingSubgroup) (hτ : (τ : Gal(Ω F / F)) = σ) :
        (KummerFixing.kummerChar (base K F) hm.ne' (mem_base_of_pow_eq_one K hm.ne')
          (Units.map (geomFieldEquiv K F).toMonoidHom (a : (geomField K F)ˣ)) τ : Ω F) =
        KummerFixing.kummerChar (base K F) hm.ne' (mem_base_of_pow_eq_one K hm.ne')
          (Units.map (geomFieldEquiv K F).toMonoidHom (a : (geomField K F)ˣ)) σ := by
      rw [Subtype.ext hτ]
    rw [h1]
    apply Subtype.val_injective
    change ((((ψ b (toGeomPi1 K F ⟨_, hσg⟩) : rootsOfUnity m (Kbar K F)) : (Kbar K F)ˣ) :
        Kbar K F) : Ω F) = ((res K F g (((ψ a (toGeomPi1 K F σ) : rootsOfUnity m (Kbar K F)) :
          (Kbar K F)ˣ) : Kbar K F) : Kbar K F) : Ω F)
    rw [hψ, hψ, res_apply_coe, coe_geomKummerChar, coe_geomKummerChar]
    exact (KummerFixing.coe_kummerChar_conj g hg _ _ hab' _).trans
      (congrArg g (h2 _ (by simp [mul_assoc])))

end KummerCharacter

section Duality

variable {Δ KG A k Γ : Type*} [Group Δ] [TopologicalSpace Δ] [IsTopologicalGroup Δ]
  [Group KG] [AddCommGroup A] [Finite A] [Field k] {m : ℕ} [NeZero m]
  [HasEnoughRootsOfUnity k m]

/-- **Duality of Kummer characters and the Weil pairing.** Let `A` be a finite group of exponent
dividing `m`, identified with a group `KG` (`κ`) that maps injectively (`Φ`) to the characters
`Δ → μ_m` with open kernel, and let `e` be a pairing `A × A → μ_m` that is nondegenerate on the
left. Then `δ ↦` the point `ψ(δ)` with `e(ψ(δ), b) = Φ(κ⁻¹ b)(δ)` for all `b` is a surjective
homomorphism `Δ → A` with open kernel. If a family of maps `conj g` of `Δ`, surjections `s g` of
`A` and maps `σ g` of `k` is compatible with `e` and with `Φ ∘ κ⁻¹`, then
`ψ(conj g δ) = s g (ψ δ)`. -/
theorem exists_surjective_of_kummer_weil (hA : ∀ a : A, m • a = 0) (κ : KG ≃* Multiplicative A)
    (e : A →+ A →+ Additive (rootsOfUnity m k)) (he : ∀ x, (∀ y, e x y = 0) → x = 0)
    (Φ : KG →* (Δ →* rootsOfUnity m k)) (hΦ : Function.Injective Φ)
    (hΦo : ∀ x, IsOpen ((Φ x).ker : Set Δ)) (conj : Γ → Δ → Δ) (s : Γ → A →+ A)
    (σ : Γ → k → k) (hs : ∀ g, Function.Surjective (s g))
    (hw : ∀ g x y, (((Additive.toMul (e (s g x) (s g y)) : rootsOfUnity m k) : kˣ) : k) =
      σ g (((Additive.toMul (e x y) : rootsOfUnity m k) : kˣ) : k))
    (hκ : ∀ g x, ∃ x', (κ x').toAdd = s g (κ x).toAdd ∧
      ∀ δ, (((Φ x' (conj g δ) : rootsOfUnity m k) : kˣ) : k) =
        σ g (((Φ x δ : rootsOfUnity m k) : kˣ) : k)) :
    ∃ ψ : Δ →* Multiplicative A, IsOpen (ψ.ker : Set Δ) ∧ Function.Surjective ψ ∧
      ∀ g δ, (ψ (conj g δ)).toAdd = s g (ψ δ).toAdd := by
  classical
  have hexp : Monoid.exponent (Multiplicative A) ∣ m :=
    Monoid.exponent_dvd_of_forall_pow_eq_one fun x ↦ hA x.toAdd
  have : HasEnoughRootsOfUnity k (Monoid.exponent (Multiplicative A)) :=
    HasEnoughRootsOfUnity.of_dvd k hexp
  -- The Weil pairing identifies `A` with `Hom(A, kˣ)`.
  let ι : Additive (rootsOfUnity m k) →+ Additive kˣ := (rootsOfUnity m k).subtype.toAdditive
  have hι : Function.Injective ι := fun u v huv ↦
    Additive.toMul.injective (Subtype.ext (congrArg Additive.toMul huv))
  let E : A →+ (A →+ Additive kˣ) := e.compr₂ ι
  have hE : Function.Injective E := by
    refine (injective_iff_map_eq_zero E).2 fun x hx ↦ he x fun y ↦ hι ?_
    rw [map_zero]
    exact DFunLike.congr_fun hx y
  have hhom : Nat.card (A →+ Additive kˣ) = Nat.card A := by
    rw [Nat.card_congr AddMonoidHom.toMultiplicativeLeft,
      CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (Multiplicative A) k]
    rfl
  have : Finite (A →+ Additive kˣ) := Nat.finite_of_card_ne_zero (hhom ▸ Nat.card_pos.ne')
  let Ee : A ≃+ (A →+ Additive kˣ) :=
    AddEquiv.ofBijective E (hE.bijective_of_nat_card_le hhom.le)
  -- `ψ δ` is the point whose pairing with `b` is the character of `κ⁻¹ b` at `δ`.
  let χ : A → (Δ →* rootsOfUnity m k) := fun b ↦ Φ (κ.symm (Multiplicative.ofAdd b))
  have hχ (x : KG) : χ (κ x).toAdd = Φ x := by simp [χ]
  let ℓ : Δ → (A →+ Additive kˣ) := fun δ ↦
    { toFun := fun b ↦ Additive.ofMul ((χ b δ : rootsOfUnity m k) : kˣ)
      map_zero' := by simp [χ]
      map_add' := fun b b' ↦ by simp [χ, ofAdd_add] }
  have hℓ (δ : Δ) (b : A) : ℓ δ b = Additive.ofMul ((χ b δ : rootsOfUnity m k) : kˣ) := rfl
  have hℓ1 : ℓ 1 = 0 := by
    ext b
    simp [hℓ]
  have hℓmul (δ δ' : Δ) : ℓ (δ * δ') = ℓ δ + ℓ δ' := by
    ext b
    simp [hℓ, ofMul_mul]
  let ψ : Δ →* Multiplicative A :=
    { toFun := fun δ ↦ Multiplicative.ofAdd (Ee.symm (ℓ δ))
      map_one' := by
        rw [hℓ1, map_zero]
        rfl
      map_mul' := fun δ δ' ↦ by
        rw [hℓmul, map_add]
        rfl }
  have hψ (δ : Δ) : E (ψ δ).toAdd = ℓ δ := Ee.apply_symm_apply (ℓ δ)
  have hker (δ : Δ) : ψ δ = 1 ↔ ∀ x, Φ x δ = 1 := by
    have h0 : ψ δ = 1 ↔ ℓ δ = 0 := by
      rw [← hψ, map_eq_zero_iff E hE]
      exact toAdd_eq_zero.symm
    rw [h0]
    constructor
    · intro h x
      have := DFunLike.congr_fun h (κ x).toAdd
      rw [hℓ, hχ, AddMonoidHom.zero_apply] at this
      exact Subtype.ext (ofMul_eq_zero.mp this)
    · intro h
      ext b
      rw [hℓ, h]
      rfl
  refine ⟨ψ, ?_, ?_, fun g δ ↦ ?_⟩
  · -- `ker ψ` contains the intersection of the finitely many open kernels of the characters.
    have : Finite KG := Finite.of_equiv _ κ.symm.toEquiv
    have hU : IsOpen (⋂ x, ((Φ x).ker : Set Δ)) := isOpen_iInter_of_finite hΦo
    refine Subgroup.isOpen_of_mem_nhds _ (g := 1) (Filter.mem_of_superset
      (hU.mem_nhds (Set.mem_iInter.2 fun x ↦ (Φ x).ker.one_mem)) fun δ hδ ↦ ?_)
    exact (hker δ).2 fun x ↦ Set.mem_iInter.1 hδ x
  · -- The characters `Φ x`, as many as the points of `A`, factor through `Δ / ker ψ ≅ range ψ`,
    -- which has as many characters as points.
    let R := ψ.range
    have hexpR : Monoid.exponent R ∣ m :=
      Monoid.exponent_dvd_of_forall_pow_eq_one fun x ↦ Subtype.ext (by
        rw [Subgroup.coe_pow, Subgroup.coe_one]
        exact Monoid.exponent_dvd_iff_forall_pow_eq_one.mp hexp _)
    have : HasEnoughRootsOfUnity k (Monoid.exponent R) := HasEnoughRootsOfUnity.of_dvd k hexpR
    let j : KG → (R →* kˣ) := fun x ↦
      (QuotientGroup.lift ψ.ker (((rootsOfUnity m k).subtype).comp (Φ x)) fun δ hδ ↦ by
          rw [MonoidHom.mem_ker, MonoidHom.comp_apply, (hker δ).1 hδ x, map_one]).comp
        (QuotientGroup.quotientKerEquivRange ψ).symm.toMonoidHom
    have hj : Function.Injective j := by
      intro x y hxy
      refine hΦ (MonoidHom.ext fun δ ↦ Subtype.ext ?_)
      have hq : (QuotientGroup.quotientKerEquivRange ψ).symm ⟨ψ δ, δ, rfl⟩ =
          (δ : Δ ⧸ ψ.ker) :=
        (MulEquiv.symm_apply_eq _).2 (Subtype.ext rfl)
      have := DFunLike.congr_fun hxy ⟨ψ δ, δ, rfl⟩
      simp only [j, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hq,
        QuotientGroup.lift_mk] at this
      exact this
    have hcardR : Nat.card (R →* kˣ) = Nat.card R :=
      CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity R k
    have : Finite (R →* kˣ) := Nat.finite_of_card_ne_zero (hcardR ▸ Nat.card_pos.ne')
    have h1 : Nat.card (Multiplicative A) ≤ Nat.card R := by
      rw [← Nat.card_congr κ.toEquiv, ← hcardR]
      exact Nat.card_le_card_of_injective j hj
    exact MonoidHom.range_eq_top.mp (Subgroup.eq_top_of_le_card _ h1)
  · -- Equivariance, from that of `e` and of `Φ ∘ κ⁻¹`.
    apply hE
    rw [hψ]
    ext b
    obtain ⟨b, rfl⟩ := hs g b
    obtain ⟨x', hx', hΦx'⟩ := hκ g (κ.symm (Multiplicative.ofAdd b))
    rw [MulEquiv.apply_symm_apply, toAdd_ofAdd] at hx'
    have hχ' : χ (s g b) = Φ x' := by rw [← hx', hχ]
    have key : ((Additive.toMul (ℓ (conj g δ) (s g b)) : kˣ) : k) =
        ((Additive.toMul (E (s g (ψ δ).toAdd) (s g b)) : kˣ) : k) := by
      change (((χ (s g b) (conj g δ) : rootsOfUnity m k) : kˣ) : k) =
        (((Additive.toMul (e (s g (ψ δ).toAdd) (s g b)) : rootsOfUnity m k) : kˣ) : k)
      rw [hw, hχ', hΦx']
      congr 1
      exact (congrArg (fun u ↦ ((Additive.toMul u : kˣ) : k))
        (DFunLike.congr_fun (hψ δ) b)).symm
    exact key

end Duality

end

end SectionConjecture.Standard
