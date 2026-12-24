import SectionConjecture.Standard.KummerDivisors
import SectionConjecture.Standard.AbelJacobiSystem
import SectionConjecture.Standard.JacobianUnique
import SectionConjecture.Foundations.CurveJacobian

/-!
# The monodromy of `[p^n]` on the geometric curve

An input of `Standard.exists_surjective_geometricPi1_torsion`
(`Standard/GeometricAbelianization.lean`): a surjective `G_K`-equivariant homomorphism
`ψ : Δ_X → J_X(K̄)[m]` with open kernel, `m = p^n`. Let `L = K̄(X)` be the function field of the
geometric curve. The map is the dual of the Kummer characters, through the Weil pairing:

* `exists_kummerCharacter` (**standard result**): `a ↦ (δ ↦ δ(a^{1/m}) / a^{1/m})` is an injective,
  Galois-equivariant homomorphism from the Kummer group `{a ∈ Lˣ : div a ∈ m · Div(L)} / (Lˣ)^m`
  (`KummerGroup`) to the characters `Δ_X → μ_m` with open kernel.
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

variable {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]

/-- **Standard result.** The Kummer characters of the geometric fundamental group. Let `F/K` be the
function field of a curve `X` over a field of characteristic zero, `K̄` the algebraic closure of `K`
in `Ω`, `L = Frac(K̄ ⊗_K F)` the function field of `X_{K̄}`, and `m ≥ 1`. There is an injective
homomorphism `Φ` from the Kummer group `{a ∈ Lˣ : div a ∈ m · Div(L)} / (Lˣ)^m` to the
homomorphisms `Δ_X → μ_m(K̄)` such that every `Φ a` has open kernel and
`Φ(γ · a)(γ δ γ⁻¹) = g (Φ a δ)` for `γ ∈ π₁(X)` with image `g ∈ G_K`, where `γ · a` is the image of
`a` under `g ⊗ 1` (`extendConstants`).

`Φ` is the Kummer pairing `Φ a δ = δ(α) / α` for `α ∈ Ω` with `α^m = a`, along `L ≅ F K̄ ⊆ Ω`
(`K̄ ⊗_K F` is a domain, `ConstantExtension.tensor_domain`). The inertia groups fix `α`: as
`m ∣ ord_R a` at every place `R`, `L(α)/L` is unramified (H. Stichtenoth, *Algebraic Function
Fields and Codes*, 2nd ed., GTM 254, Springer, 2009, Proposition 3.7.3). So `δ ∈ Δ_X` acts on `α`;
`δ(α)/α` lies in `μ_m(Ω) = μ_m(K̄)`, and it depends neither on `α` nor on the class of `a`, since
`Δ_X` fixes `F K̄`. The kernel of `Φ a` contains the open subgroup fixing `α`. If `Φ a = 1`, then
`α` is fixed by `Gal(Ω/F K̄)`, the preimage of `Δ_X`, so `α ∈ F K̄` and `a ∈ (Lˣ)^m`: this is the
injective half of Kummer theory (S. Lang, *Algebra*, rev. 3rd ed., GTM 211, Springer, 2002,
Chapter VI, §8, Theorem 8.1), which needs no Hilbert 90. A lift of `γ` to `Gal(Ω/F)` acts on
`F K̄` as `g ⊗ 1` and sends `α` to an `m`-th root of `γ · a`, which gives the equivariance. With
`card_hom_rootsOfUnity_eq_card_kummerGroup`, `Φ` is a bijection onto the characters with open
kernel. In étale terms: `Δ_X = π₁(X_{K̄})` (A. Grothendieck, SGA 1, Exposé V, Proposition 8.2), so
the continuous characters `Δ_X → μ_m` are `H¹(X_{K̄}, μ_m)`, and the Kummer sequence
`1 → μ_m → 𝔾_m → 𝔾_m → 1` identifies `H¹(X_{K̄}, μ_m)` with the Kummer group, since `K̄ˣ` is
divisible (J. S. Milne, *Étale cohomology*, Princeton, 1980, Chapter III, Proposition 4.11 and its
proof). The identification is functorial, hence `G_K`-equivariant. Once the ramification criterion
for TauCeti's `kummerMap` and the equivariant comparison of `Δ_X`-characters with unramified
classes (planned on #1313) are on `main`, this is a corollary of them.

Searched Mathlib, TauCeti, openai/math and the other pinned dependencies. Mathlib's
`FieldTheory/KummerExtension.lean` treats one cyclic extension `K[X]/(X^n - a)`; TauCeti has the
ramification of `y^n = u` (`Place.ramificationIdx_eq_one_of_pow_eq_of_dvd_ord`). Nothing relates
the characters of `Δ_X` to radicals. -/
theorem exists_kummerCharacter (hF : IsCurveFunctionField K F) (m : ℕ) (hm : 0 < m)
    (L : Type) [Field L] [Algebra (Kbar K F) L] [Algebra (Kbar K F ⊗[K] F) L]
    [IsScalarTower (Kbar K F) (Kbar K F ⊗[K] F) L] [IsFractionRing (Kbar K F ⊗[K] F) L]
    (hL : IsFunctionField (Kbar K F) L) :
    ∃ Φ : KummerGroup hL m →* ((pi1Res K F).ker →* rootsOfUnity m (Kbar K F)),
      Function.Injective Φ ∧ (∀ x, IsOpen ((Φ x).ker : Set (pi1Res K F).ker)) ∧
      ∀ (γ : Pi1 K F) (a b : divisibleUnits hL m),
        (b : Lˣ) = Units.map
          (ConstantExtension.extendConstants (E := F) (L := L) (pi1Res K F γ) : L →* L) a →
        ∀ δ, (((Φ b (MulAut.conjNormal γ δ) : rootsOfUnity m (Kbar K F)) : (Kbar K F)ˣ) :
            Kbar K F) =
          pi1Res K F γ (((Φ a δ : rootsOfUnity m (Kbar K F)) : (Kbar K F)ˣ) : Kbar K F) := by
  sorry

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
