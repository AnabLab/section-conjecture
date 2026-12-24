import SectionConjecture.AbelianVarieties.GoodReduction

/-!
# Points of a good model over the fixed field of a residue field endomorphism

Draft §2, `intnorms.tex` l.441: the points of the special fibre fixed by a power of Frobenius
"form a finite group". For a good model `𝒜` over `O`, a valuation subring `W` over `O`, and an
endomorphism `σ` of the residue field `κ` of `W` over `O` with finitely many fixed points, the
points of `𝒜` over `κ` fixed by `σ` are finite.

Searched Mathlib, TauCeti and openai/math: openai/math's finiteness of field-valued points is for
quasi-finite morphisms (`finite_fieldPoints_of_isFinite`), not for points over a finite field of a
scheme of finite type.

The proof works over any affine base:
* `finite_setOf_ringHom_of_finiteType`: ring maps out of an algebra of finite type over `A` that
  extend a given map on `A` and take values in a finite set are finitely many.
* `exists_SpecMap_comp_fromSpec_eq`: a morphism `Spec R → X` from a local ring `R` whose closed
  point lies in an affine open `U` of `X` comes from a ring map `Γ(X, U) → R`.
* `finite_fixed_points_of_locallyOfFiniteType`: for a scheme `X` locally of finite type and
  quasi-compact over `Spec R`, a field `K` over `R` and an endomorphism `σ` of `K` with finitely
  many fixed points, finitely many `K`-points of `X` over `R` are fixed by `σ`.
-/

namespace SectionConjecture.Standard

section General

open AlgebraicGeometry CategoryTheory

universe u

/-- Ring maps `φ : B → C` with `φ ∘ ψ = c`, for `ψ : A → B` of finite type, that take values in a
finite set `T` are finitely many: they are determined by their values on finitely many generators
of `B` over `A`. -/
theorem finite_setOf_ringHom_of_finiteType {A B C : Type*} [CommRing A] [CommRing B]
    [CommSemiring C] {ψ : A →+* B} (hψ : ψ.FiniteType) (c : A →+* C) {T : Set C} (hT : T.Finite) :
    {φ : B →+* C | φ.comp ψ = c ∧ ∀ b, φ b ∈ T}.Finite := by
  let _ := ψ.toAlgebra
  let _ := c.toAlgebra
  obtain ⟨s, hs⟩ := hψ.out
  have : Finite T := hT.to_subtype
  let S := {φ : B →+* C | φ.comp ψ = c ∧ ∀ b, φ b ∈ T}
  -- An element of `S` is an `A`-algebra map, so it is determined by its values on `s`.
  let a : S → B →ₐ[A] C := fun φ => { φ.1 with commutes' := fun r => congr($(φ.2.1) r) }
  refine Set.finite_coe_iff.mp (Finite.of_injective (fun (φ : S) (b : s) => (⟨φ.1 b, φ.2.2 b⟩ : T))
    fun φ₁ φ₂ h => ?_)
  have hext : a φ₁ = a φ₂ :=
    AlgHom.ext_of_adjoin_eq_top hs fun b hb => congr((($h) ⟨b, hb⟩ : C))
  exact Subtype.ext (RingHom.ext fun b => congr($hext b))

/-- A morphism `x : Spec R → X` from the spectrum of a local ring `R`, whose closed point lies in
an affine open `U` of `X`, is `Spec φ : Spec R → Spec Γ(X, U)` followed by the open immersion
`Spec Γ(X, U) ≅ U ⊆ X`, for a ring map `φ : Γ(X, U) → R`. -/
theorem exists_SpecMap_comp_fromSpec_eq {R : CommRingCat.{u}} [IsLocalRing R] {X : Scheme.{u}}
    (x : Spec R ⟶ X) {U : X.Opens} (hU : IsAffineOpen U)
    (hx : x (IsLocalRing.closedPoint R) ∈ U) :
    ∃ φ : Γ(X, U) ⟶ R, Spec.map φ ≫ hU.fromSpec = x := by
  have e := IsAffineOpen.SpecMap_appLE_fromSpec x hU (isAffineOpen_top _)
    (Scheme.preimage_eq_top_of_closedPoint_mem x hx).ge
  rw [IsAffineOpen.fromSpec_top, Iso.eq_inv_comp, Scheme.isoSpec_Spec_hom,
    ← Spec.map_comp_assoc] at e
  exact ⟨_, e⟩

/-- **Points over the fixed field of an endomorphism.** Let `X` be a scheme locally of finite type
and quasi-compact over `Spec R`, let `g : R → K` be a ring map to a field, and let `σ` be an
endomorphism of `K` with finitely many fixed points. Then finitely many `K`-points of `X` over
`Spec R` are fixed by `σ`.

Cover `X` by finitely many affine opens `U`. Each `Γ(X, U)` is of finite type over `R`, and a
fixed point through `U` comes from a ring map `Γ(X, U) → K` over `R` with values in the fixed
field of `σ` (`exists_SpecMap_comp_fromSpec_eq`). These are finitely many
(`finite_setOf_ringHom_of_finiteType`). -/
theorem finite_fixed_points_of_locallyOfFiniteType {R K : Type u} [CommRing R] [Field K]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) [LocallyOfFiniteType f] [QuasiCompact f]
    (g : R →+* K) (σ : K →+* K) (hfin : Finite {y // σ y = y}) :
    {x : Spec (.of K) ⟶ X | x ≫ f = Spec.map (CommRingCat.ofHom g) ∧
      Spec.map (CommRingCat.ofHom σ) ≫ x = x}.Finite := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  obtain ⟨s, hs, hcov⟩ := (isCompact_iff_finite_and_eq_biUnion_affineOpens
    (U := (⊤ : X.Opens))).mp (by simpa using isCompact_univ)
  have hT : {y | σ y = y}.Finite := Set.finite_coe_iff.mp hfin
  -- The fixed points through `U ∈ s` come from ring maps `Γ(X, U) → K` in a finite set.
  refine (hs.biUnion fun U _ => ((finite_setOf_ringHom_of_finiteType
    (f.finiteType_appLE (isAffineOpen_top _) U.2 le_top)
    (g.comp (Scheme.ΓSpecIso (.of R)).hom.hom) hT).image
      fun φ => Spec.map (CommRingCat.ofHom φ) ≫ U.2.fromSpec)).subset ?_
  rintro x ⟨hxf, hxσ⟩
  have hP : x (IsLocalRing.closedPoint (CommRingCat.of K)) ∈ (⊤ : X.Opens) := trivial
  rw [hcov] at hP
  simp only [TopologicalSpace.Opens.mem_iSup] at hP
  obtain ⟨⟨U, hU⟩, hUs, hxU⟩ := hP
  replace hU : IsAffineOpen U := hU
  obtain ⟨φ, hφ⟩ := exists_SpecMap_comp_fromSpec_eq x hU hxU
  refine Set.mem_biUnion hUs ⟨φ.hom, ⟨?_, fun b => ?_⟩, hφ⟩
  · -- `φ` is a map over `R`, because `x` is a morphism over `Spec R`.
    have h1 := IsAffineOpen.SpecMap_appLE_fromSpec f (isAffineOpen_top _) hU le_top
    rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv] at h1
    have h2 : Spec.map ((Scheme.ΓSpecIso _).inv ≫ f.appLE ⊤ U le_top ≫ φ) =
        Spec.map (CommRingCat.ofHom g) := by
      rw [← hxf, ← hφ, Spec.map_comp, Spec.map_comp, Category.assoc, h1, Category.assoc]
    exact congrArg CommRingCat.Hom.hom ((Iso.inv_comp_eq _).mp (Spec.map_injective h2))
  · -- `φ` takes values in the fixed field of `σ`, because `x` is fixed by `σ`.
    have h3 : Spec.map (φ ≫ CommRingCat.ofHom σ) ≫ hU.fromSpec = Spec.map φ ≫ hU.fromSpec := by
      rw [Spec.map_comp, Category.assoc, hφ, hxσ]
    exact congr($(Spec.map_injective ((cancel_mono hU.fromSpec).mp h3)) b)

end General

variable {k : Type} [Field k] {A : SAV.AbVar k} {O : ValuationSubring k} (𝒜 : A.GoodModel O)
  {Ω : Type} [Field Ω] [Algebra k Ω] {W : ValuationSubring Ω}

/-- **Standard result.** (Points over a finite field.) Let `σ` be an endomorphism of the residue
field `κ` of `W` that fixes the image of `O`, with finitely many fixed points. Then finitely many
`κ`-points of the good model `𝒜` are fixed by `σ`.

A morphism `Spec κ → 𝒜` is a point `P ∈ 𝒜` with an embedding `ι : κ(P) → κ` (The Stacks Project,
Lemma 26.13.1, Tag 01J6), and it is fixed by `σ` exactly when `ι(κ(P))` lies in the finite fixed
field `F` of `σ`. Such `P` lie over the closed point of `Spec O`, and the special fibre is of
finite type over the residue field of `O` because `𝒜` is proper. A scheme of finite type over a
field has finitely many points with values in the finite field `F`: on each of finitely many
affine opens `Spec κ(O)[x₁, …, xₙ]/I` they are points of `Fⁿ`. -/
theorem finite_fixed_pointMap (hW : W.comap (algebraMap k Ω) = O)
    (σ : IsLocalRing.ResidueField W →+* IsLocalRing.ResidueField W)
    (hσ : σ.comp (residueMap hW) = residueMap hW) (hfin : Finite {y // σ y = y}) :
    Finite {x : 𝒜.PointOf (residueMap hW) // 𝒜.pointMap σ hσ x = x} := by
  -- A point is determined by its underlying morphism of schemes `Spec κ → 𝒜`.
  have := (finite_fixed_points_of_locallyOfFiniteType 𝒜.sch.hom (residueMap hW) σ hfin).to_subtype
  refine @Finite.of_injective _ _ this (fun x => ⟨(Additive.toMul x.1).left,
    CategoryTheory.Over.w (Additive.toMul x.1),
    congrArg (fun y => (Additive.toMul y).left) x.2⟩) fun x y hxy => ?_
  exact Subtype.ext (Additive.toMul.injective (CategoryTheory.Over.OverMorphism.ext
    congr(($hxy).1)))

end SectionConjecture.Standard
