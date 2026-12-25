import SectionConjecture.PartI.LocalGoodModels
import OAI.NumberTheory.ShaAV.Statement.H1
import SectionConjecture.Standard.InvariantDivisorClass

/-!
# Rational points of a Jacobian are sums of traces of Abel–Jacobi values

Input of `SplitLocal.splitnorm_closedPoints` (draft §4, `splitlocal.tex` l.348–350, "divisor
representation using `o_n`"). For a curve `C` over a perfect field `k` with a `k`-point `o`, every
point of `J_C(k)` is the class of a `k`-rational divisor of degree zero, and so an integral
combination of the traces `Tr_{K/k} [x − o]` over closed points `x ∈ C(K)`, `K/k` finite.

* `JacobianData.exists_galoisInvariant_divisor` (standard): `P ∈ J(k)` is, in `J(k̄)`, the class
  `∑ n_y a_o(y)` of a `Gal(k̄/k)`-invariant divisor `∑ n_y y` of degree zero on `C_k̄`;
* `exists_sum_eq_sum_finsum_orbit`: an invariant divisor is a combination of orbits;
* `exists_map_finsum_orbit_eq`: the sum over the orbit of `y ∈ X(k̄)` is the trace
  `∑_τ τ(φ(x))` over the `k`-embeddings `τ : K → Ω` of the field of definition `K` of `y`.
-/

noncomputable section

namespace SectionConjecture

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry

variable {k : Type} [Field k]

/-- A finitely supported function `D` on a `G`-set, constant on orbits, is an integral combination
of orbit sums: `∑_a D(a) f(a) = ∑_i D(y_i) ∑_{a ∈ G y_i} f(a)`. -/
theorem exists_sum_eq_sum_finsum_orbit {G α M : Type*} [Group G]
    [MulAction G α] [AddCommGroup M] (D : α →₀ ℤ) (hD : ∀ (g : G) a, D (g • a) = D a)
    (f : α → M) :
    ∃ (N : ℕ) (y : Fin N → α),
      (D.sum fun a n ↦ n • f a) = ∑ i, D (y i) • ∑ᶠ a ∈ MulAction.orbit G (y i), f a := by
  classical
  let π : α → Quotient (MulAction.orbitRel G α) := Quotient.mk _
  let S := D.support.image π
  refine ⟨S.card, fun i ↦ (S.equivFin.symm i).1.out, ?_⟩
  rw [Finsupp.sum, ← Finset.sum_fiberwise_of_maps_to (g := π) (t := S)
    (fun a ha ↦ Finset.mem_image_of_mem π ha), ← Finset.sum_coe_sort S]
  refine Fintype.sum_equiv S.equivFin _ _ fun q ↦ ?_
  simp only [Equiv.symm_apply_apply]
  obtain ⟨a₀, ha₀, hq⟩ := Finset.mem_image.mp q.2
  have hmem : ∀ a, π a = q.1 ↔ a ∈ MulAction.orbit G q.1.out := fun a ↦ by
    rw [← MulAction.orbitRel_apply, ← Quotient.eq (r := MulAction.orbitRel G α),
      Quotient.out_eq]
  have hval : ∀ a, π a = q.1 → D a = D q.1.out := fun a ha ↦ by
    obtain ⟨g, rfl⟩ := (hmem a).mp ha
    exact hD g _
  have hset : ((D.support.filter fun a ↦ π a = q.1 : Finset α) : Set α) =
      MulAction.orbit G q.1.out := by
    ext a
    rw [Finset.coe_filter, Set.mem_ofPred_eq, Finsupp.mem_support_iff, ← hmem]
    refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
    rw [hval a h, ← hval a₀ hq]
    exact Finsupp.mem_support_iff.mp ha₀
  rw [← hset, finsum_mem_coe_finset, Finset.smul_sum]
  exact Finset.sum_congr rfl fun a ha ↦ by rw [hval a (Finset.mem_filter.mp ha).2]

/-- Every `k`-embedding of a subextension of `k̄/k` into `k̄` extends to an automorphism of
`k̄`. -/
theorem exists_algEquiv_comp_val
    (F : IntermediateField k (AlgebraicClosure k)) (σ : F →ₐ[k] AlgebraicClosure k) :
    ∃ g : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k,
      (g : AlgebraicClosure k →ₐ[k] AlgebraicClosure k).comp F.val = σ := by
  let τ := σ.liftNormal (AlgebraicClosure k)
  refine ⟨AlgEquiv.ofBijective τ (Algebra.IsAlgebraic.algHom_bijective τ), ?_⟩
  ext x
  exact σ.liftNormal_commutes (AlgebraicClosure k) x

/-- The ring of an affine open patch of a `k`-scheme locally of finite type is of finite type. -/
theorem finiteType_of_patch {X : Over (Spec (.of k))}
    [LocallyOfFiniteType X.hom] {R : Type} [CommRing R] [Algebra k R] (i : SAV.spec k R ⟶ X)
    [IsOpenImmersion i.left] : Algebra.FiniteType k R := by
  have h : LocallyOfFiniteType (SAV.spec k R).hom := by
    rw [← Over.w i]
    infer_instance
  exact RingHom.finiteType_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp h)

/-- **Orbit sums are traces.** Let `X/k` be locally of finite type, `φ : X → B` a morphism to an
abelian variety, `j : k̄ → Ω` a `k`-embedding, and `y ∈ X(k̄)`. Let `F ⊆ k̄` be the field of
definition of `y` and `K = j(F)`, so `y` comes from `x ∈ X(K)`. The `Gal(k̄/k)`-orbit of `y` is
in bijection with the `k`-embeddings of `F` into `k̄`, so the image in `B(Ω)` of the sum of `φ`
over the orbit is `Tr_{K/k} φ(x) = ∑_τ τ(φ(x))` over the `k`-embeddings `τ : K → Ω`. -/
theorem exists_map_finsum_orbit_eq {X : Over (Spec (.of k))}
    [LocallyOfFiniteType X.hom] (B : SAV.AbVar k) (φ : X ⟶ B.sch) (Ω : Type) [Field Ω]
    [Algebra k Ω] (j : AlgebraicClosure k →ₐ[k] Ω) (y : SAV.spec k (AlgebraicClosure k) ⟶ X) :
    ∃ (K : IntermediateField k Ω) (_ : FiniteDimensional k K) (x : SAV.spec k K ⟶ X),
      B.map j (∑ᶠ z ∈ Set.range fun g : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k ↦
          SAV.specMap (g : AlgebraicClosure k →ₐ[k] AlgebraicClosure k) ≫ y,
          show B.Point (AlgebraicClosure k) from Additive.ofMul (z ≫ φ)) =
        ∑ᶠ τ : K →ₐ[k] Ω, B.map τ (Additive.ofMul (x ≫ φ)) := by
  obtain ⟨R, _, _, i, f, _, rfl⟩ := SAV.point_in_patch y
  have := finiteType_of_patch i
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := k) (A := R)
  -- The field of definition `F` of the point, generated by the image of `f : R → k̄`.
  let F := IntermediateField.adjoin k (Set.range f)
  have hF : F = IntermediateField.adjoin k (f '' s) := by
    refine le_antisymm (IntermediateField.adjoin_le_iff.mpr ?_)
      (IntermediateField.adjoin.mono _ _ _ (Set.image_subset_range _ _))
    rintro _ ⟨r, rfl⟩
    have hr : f r ∈ (Algebra.adjoin k (s : Set R)).map f :=
      Subalgebra.mem_map.mpr ⟨r, hs ▸ Algebra.mem_top, rfl⟩
    rw [AlgHom.map_adjoin] at hr
    exact IntermediateField.algebra_adjoin_le_adjoin k _ hr
  have : FiniteDimensional k F := hF ▸
    IntermediateField.finiteDimensional_adjoin fun x _ ↦ Algebra.IsIntegral.isIntegral x
  let fF : R →ₐ[k] F := f.codRestrict F.toSubalgebra fun r ↦
    IntermediateField.subset_adjoin k _ ⟨r, rfl⟩
  let xF : SAV.spec k F ⟶ X := SAV.specMap fF ≫ i
  -- The orbit of the point is the set of its images under the `k`-embeddings of `F`.
  let e : (F →ₐ[k] AlgebraicClosure k) → (SAV.spec k (AlgebraicClosure k) ⟶ X) :=
    fun σ ↦ SAV.specMap σ ≫ xF
  have he' (σ : F →ₐ[k] AlgebraicClosure k) : e σ = SAV.specMap (σ.comp fF) ≫ i := by
    simp only [e, xF, SAV.specMap_comp, Category.assoc]
  have hg (g : AlgebraicClosure k →ₐ[k] AlgebraicClosure k) :
      SAV.specMap g ≫ SAV.specMap f ≫ i = e (g.comp F.val) := by
    rw [he', ← Category.assoc, ← SAV.specMap_comp]
    rfl
  have he : Function.Injective e := fun σ σ' h ↦ by
    rw [he', he'] at h
    have h' := SAV.specMap_patch_injective i h
    refine IntermediateField.adjoin_algHom_ext k fun _ ⟨r, hr⟩ ↦ ?_
    subst hr
    exact AlgHom.congr_fun h' r
  have horb : (Set.range fun g : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k ↦
      SAV.specMap (g : AlgebraicClosure k →ₐ[k] AlgebraicClosure k) ≫ SAV.specMap f ≫ i) =
        Set.range e := by
    ext z
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨_, (hg _).symm⟩
    · rintro ⟨σ, rfl⟩
      obtain ⟨g, rfl⟩ := exists_algEquiv_comp_val F σ
      exact ⟨g, hg _⟩
  rw [horb, finsum_mem_range he]
  -- Move to `K = j(F) ⊆ Ω`.
  let eK : F ≃ₐ[k] F.map j := F.equivMap j
  have : FiniteDimensional k (F.map j) := LinearEquiv.finiteDimensional eK.toLinearEquiv
  refine ⟨F.map j, this, SAV.specMap (eK : F →ₐ[k] F.map j) ≫ xF, ?_⟩
  let : Algebra (AlgebraicClosure k) Ω := j.toRingHom.toAlgebra
  have : IsScalarTower k (AlgebraicClosure k) Ω := .of_algHom j
  let eΩ : (F →ₐ[k] AlgebraicClosure k) ≃ (F →ₐ[k] Ω) :=
    Algebra.IsAlgebraic.algHomEquivAlgHomOfSplits Ω (AlgebraicClosure k)
      fun _ ↦ IsAlgClosed.splits _
  let eT : (F →ₐ[k] AlgebraicClosure k) ≃ (F.map j →ₐ[k] Ω) :=
    eΩ.trans (AlgEquiv.arrowCongr eK AlgEquiv.refl)
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, map_sum]
  refine Fintype.sum_equiv eT _ _ fun σ ↦ ?_
  have h1 : (eT σ).comp (eK : F →ₐ[k] F.map j) = j.comp σ := by
    ext a
    change eΩ σ (eK.symm (eK a)) = j (σ a)
    rw [AlgEquiv.symm_apply_apply]
    rfl
  let Q : B.Point F := Additive.ofMul (xF ≫ φ)
  change B.map j (B.map σ Q) = B.map (eT σ) (B.map (eK : F →ₐ[k] F.map j) Q)
  rw [← SAV.AbVar.map_comp, ← SAV.AbVar.map_comp, h1]

namespace JacobianData

variable {C : SmoothProjCurve k}

/-- **Standard result.** Let `C` be a smooth projective geometrically integral curve over a
perfect field `k`, `𝒥` a Jacobian of `C` (`JacobianData`), `o ∈ C(k)`, `k̄` an algebraic closure
and `a_o : C → J` the Abel–Jacobi map of `𝒥` at `o`, over `k`. Then every `P ∈ J(k)` is the class
of a `Gal(k̄/k)`-invariant divisor `D = ∑ n_y y` of degree zero on `C_k̄`:
`P = ∑ n_y a_o(y)` in `J(k̄)`.

`(J, a_o)` is the Albanese variety of `(C, o)` (`JacobianData.isAlbanese`), so it is isomorphic to
Milne's Jacobian with the map `f^o : x ↦ [x − o]` (J. S. Milne, *Jacobian Varieties*, in
*Arithmetic Geometry*, Springer, 1986, Proposition 6.1 and §2). As `C(k) ≠ ∅`, the map `ι` of
Milne's Theorem 1.1 (§1; Theorem III.1.6 of his notes *Abelian Varieties*) is an isomorphism
`Pic⁰(C_{k'}) → J(k')` for `k' = k` and `k' = k̄`, natural in `k'`. So `P` is the class of a
divisor `D₀` of degree zero on `C`, and `P` in `J(k̄)` is the class of `D = D₀ ×_k k̄`, which is
`∑ n_y [y − o] ↦ ∑ n_y a_o(y)` as `deg D = 0`. As `k` is perfect, the pullback of a closed point
of `C` is the reduced sum of its `Gal(k̄/k)`-orbit of geometric points, so `D` is invariant
(J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., Springer, 2009, §II.3: divisors
defined over `K` are the `Gal(K̄/K)`-invariant ones).

Search: not in Mathlib, TauCeti or openai/math (searched `Pic`, `Picard`, `Divisor`,
`AbelJacobi`). `JacobianData.abel_jacobi` (`Standard/AbelJacobiTheorem.lean`) is the analogue
over an algebraically closed field, phrased with the places of the function field, without the
Galois action; `Standard/PicardDescent.lean` constructs a Picard scheme but does not identify its
rational points with divisor classes. -/
theorem exists_galoisInvariant_divisor [PerfectField k] (𝒥 : JacobianData k C)
    (o : C.Point k) (P : (ofTC 𝒥.J).Point k) :
    ∃ D : (SAV.spec k (AlgebraicClosure k) ⟶ C.toOver) →₀ ℤ,
      (∀ (g : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) y,
        D (SAV.specMap (g : AlgebraicClosure k →ₐ[k] AlgebraicClosure k) ≫ y) = D y) ∧
      (D.sum fun _ n ↦ n) = 0 ∧
      (ofTC 𝒥.J).map (Algebra.ofId k (AlgebraicClosure k)) P =
        D.sum fun y n ↦ n • show (ofTC 𝒥.J).Point (AlgebraicClosure k) from
          Additive.ofMul (y ≫ (baseChangeSelfIso C.toOver).inv ≫ 𝒥.abelJacobi k o ≫
            (baseChangeSelfIso 𝒥.J.toOver).hom) := by
  -- Transfer from a coherent system `𝒮`, whose Jacobian is `𝒥.J` by the Albanese property at `o`.
  obtain ⟨𝒮⟩ := SmoothProjCurve.exists_abelJacobiSystem C
  let e := (𝒮.isAlbanese k o).uniqueUpToIso (𝒥.isAlbanese k o)
  have he : 𝒮.abelJacobi k o ≫ AbelianVariety.Hom.toOverHom e.hom = 𝒥.abelJacobi k o :=
    (𝒮.isAlbanese k o).comp_uniqueUpToIso_hom (𝒥.isAlbanese k o)
  let ψ : 𝒮.J.toOver ≅ 𝒥.J.toOver := (abelianVarietySelfIso 𝒮.J).symm ≪≫
    AbelianVariety.isoToOver e ≪≫ abelianVarietySelfIso 𝒥.J
  have hψ : IsMonHom ψ.hom := by
    have := isMonHom_abelianVarietySelfIso 𝒮.J
    have := isMonHom_abelianVarietySelfIso 𝒥.J
    have : IsMonHom (AbelianVariety.isoToOver e).hom := by
      rw [AbelianVariety.isoToOver_hom]
      infer_instance
    change IsMonHom ((abelianVarietySelfIso 𝒮.J).inv ≫ (AbelianVariety.isoToOver e).hom ≫
      (abelianVarietySelfIso 𝒥.J).hom)
    infer_instance
  let Ψ : (ofTC 𝒮.J).Point (AlgebraicClosure k) →+ (ofTC 𝒥.J).Point (AlgebraicClosure k) :=
    { toFun := fun Q ↦ Additive.ofMul (Additive.toMul Q ≫ ψ.hom)
      map_zero' := congrArg Additive.ofMul
        (MonObj.one_comp (M := 𝒮.J.toOver) (X := SAV.spec k (AlgebraicClosure k)) ψ.hom)
      map_add' := fun Q Q' ↦ congrArg Additive.ofMul
        (MonObj.mul_comp (M := 𝒮.J.toOver) (Additive.toMul Q) (Additive.toMul Q') ψ.hom) }
  let Pm : SAV.spec k k ⟶ 𝒥.J.toOver := Additive.toMul P
  obtain ⟨D, hD, hdeg, hP⟩ := 𝒮.exists_galoisInvariant_divisor o (Additive.ofMul (Pm ≫ ψ.inv))
  refine ⟨D, hD, hdeg, ?_⟩
  have h := congrArg Ψ hP
  rw [map_finsuppSum] at h
  refine Eq.trans ?_ (h.trans (Finsupp.sum_congr fun y _ ↦ ?_))
  · have h₂ : SAV.specMap (Algebra.ofId k (AlgebraicClosure k)) ≫ Pm =
        (SAV.specMap (Algebra.ofId k (AlgebraicClosure k)) ≫ Pm ≫ ψ.inv) ≫ ψ.hom := by
      rw [Category.assoc, Category.assoc, ψ.inv_hom_id, Category.comp_id]
    exact congrArg Additive.ofMul h₂
  · rw [map_zsmul]
    congr 1
    have h₂ : ((baseChangeSelfIso C.toOver).inv ≫ 𝒮.abelJacobi k o ≫
        (abelianVarietySelfIso 𝒮.J).hom) ≫ ψ.hom =
          (baseChangeSelfIso C.toOver).inv ≫ 𝒥.abelJacobi k o ≫
            (abelianVarietySelfIso 𝒥.J).hom := by
      rw [← he]
      change _ ≫ ((abelianVarietySelfIso 𝒮.J).inv ≫ (AbelianVariety.isoToOver e).hom ≫
        (abelianVarietySelfIso 𝒥.J).hom) = _
      rw [AbelianVariety.isoToOver_hom]
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
    have h₃ : (y ≫ (baseChangeSelfIso C.toOver).inv ≫ 𝒮.abelJacobi k o ≫
        (abelianVarietySelfIso 𝒮.J).hom) ≫ ψ.hom =
          y ≫ (baseChangeSelfIso C.toOver).inv ≫ 𝒥.abelJacobi k o ≫
            (abelianVarietySelfIso 𝒥.J).hom := by
      rw [Category.assoc, h₂]
    exact congrArg Additive.ofMul h₃

/-- **Standard result.** Let `C` be a smooth projective geometrically integral curve over a
perfect field `k`, `𝒥` a Jacobian of `C` (`JacobianData`), `o ∈ C(k)`, and `Ω/k` algebraically
closed. Write `a_o : C → J` for the Abel–Jacobi map of `𝒥` at `o`, over `k`. Then every
`P ∈ J(k)` is, in `J(Ω)`, an integral combination `∑ c_i ∑_σ σ(a_o(x_i))` of traces of the values
of `a_o` at points `x_i ∈ C(K_i)`, for finite extensions `K_i/k` in `Ω`, where `σ` runs over the
`k`-embeddings `K_i → Ω`.

Proof: `(J, a_o)` is the Albanese variety of `(C, o)` (`JacobianData.isAlbanese`), so it is
isomorphic to `(Pic⁰_C, x ↦ [x − o])` (J. S. Milne, *Jacobian Varieties*, in *Arithmetic
Geometry*, Springer, 1986, Proposition 6.1 and the map `f^P` of §2). As `C(k) ≠ ∅`,
`Pic⁰_C(k) = Pic⁰(C)` (Milne, §1, the functor `P⁰_C` and Theorem 1.1), so `P` is the class of a
divisor `D = ∑ c_x x` of degree zero on `C`, a combination of closed points `x`. Embed the residue
field of `x` in `Ω` over `k`, with image `K`, giving `x_K ∈ C(K)`. As `k` is perfect, `x_Ω` is the
reduced divisor `∑_σ σ(x_K)` over the `[K : k]` embeddings `σ : K → Ω`. So the class of `D_Ω` is
`∑ c_x ∑_σ [σ(x_K) − o] = ∑ c_x ∑_σ σ(a_o(x_K))`, the terms in `o` cancelling as `deg D = 0`.

Search: not in Mathlib, TauCeti or openai/math. `JacobianData.abel_jacobi`
(`Standard/AbelJacobiTheorem.lean`) is the case of an algebraically closed `k`, phrased with the
places of the function field; `Standard/PicardDescent.lean` constructs a Picard scheme but does
not identify its rational points with divisor classes. -/
theorem exists_eq_sum_finsum_abelJacobi [PerfectField k] (𝒥 : JacobianData k C)
    (o : C.Point k) (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra k Ω]
    (P : (ofTC 𝒥.J).Point k) :
    ∃ (N : ℕ) (K : Fin N → IntermediateField k Ω) (_ : ∀ i, FiniteDimensional k (K i))
      (x : ∀ i, SAV.spec k (K i) ⟶ C.toOver) (c : Fin N → ℤ),
      (ofTC 𝒥.J).map (Algebra.ofId k Ω) P =
        ∑ i, c i • ∑ᶠ σ : K i →ₐ[k] Ω, (ofTC 𝒥.J).map σ (Additive.ofMul (x i ≫
          (baseChangeSelfIso C.toOver).inv ≫ 𝒥.abelJacobi k o ≫
            (baseChangeSelfIso 𝒥.J.toOver).hom)) := by
  obtain ⟨D, hD, -, hP⟩ := exists_galoisInvariant_divisor 𝒥 o P
  let φ : C.toOver ⟶ (ofTC 𝒥.J).sch := (baseChangeSelfIso C.toOver).inv ≫
    𝒥.abelJacobi k o ≫ (baseChangeSelfIso 𝒥.J.toOver).hom
  let : MulAction (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k)
      (SAV.spec k (AlgebraicClosure k) ⟶ C.toOver) :=
    { smul := fun g y ↦ SAV.specMap (g : AlgebraicClosure k →ₐ[k] AlgebraicClosure k) ≫ y
      one_smul := fun y ↦ by
        change SAV.specMap (AlgHom.id k _) ≫ y = y
        rw [SAV.specMap_id, Category.id_comp]
      mul_smul := fun g h y ↦ by
        change SAV.specMap ((g : AlgebraicClosure k →ₐ[k] AlgebraicClosure k).comp
          (h : AlgebraicClosure k →ₐ[k] AlgebraicClosure k)) ≫ y = _
        rw [SAV.specMap_comp, Category.assoc]
        rfl }
  obtain ⟨N, y, hy⟩ := exists_sum_eq_sum_finsum_orbit D hD
    fun z ↦ show (ofTC 𝒥.J).Point (AlgebraicClosure k) from Additive.ofMul (z ≫ φ)
  let j : AlgebraicClosure k →ₐ[k] Ω := IsAlgClosed.lift
  choose K hK x hx using fun i ↦ exists_map_finsum_orbit_eq (ofTC 𝒥.J) φ Ω j (y i)
  refine ⟨N, K, hK, x, fun i ↦ D (y i), ?_⟩
  have hj : j.comp (Algebra.ofId k (AlgebraicClosure k)) = Algebra.ofId k Ω :=
    Subsingleton.elim _ _
  rw [← hj, SAV.AbVar.map_comp, hP, hy, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_zsmul, ← hx i]
  rfl

end JacobianData

end SectionConjecture
