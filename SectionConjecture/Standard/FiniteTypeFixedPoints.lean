import SectionConjecture.AbelianVarieties.GoodReduction

/-!
# Points of a scheme of finite type fixed by a field endomorphism

Let `X` be a quasi-compact scheme locally of finite type over a ring `R`, and `κ` a field over
`R`. An endomorphism `τ` of `κ` over `R` acts on the `κ`-points of `X`. If its fixed field is
finite, only finitely many `κ`-points are fixed. Used for Lemma 4.2 (`lem:splitcount`, draft §4,
`splitlocal.tex` l.297–300): "the residual abelian variety has only finitely many points over the
corresponding finite field".
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace SectionConjecture.Standard

/-- The ring maps `B → κ` over `R` from a finitely generated `R`-algebra `B` whose image is fixed
by `τ` are finite in number, when the fixed points of `τ` are: such a map is determined by the
images of finitely many generators. -/
theorem finite_fixed_ringHom {R B κ : Type*} [CommRing R] [CommRing B] [Field κ] {ψ : R →+* B}
    (hψ : ψ.FiniteType) (g : R →+* κ) (τ : κ →+* κ) (hfin : {y : κ | τ y = y}.Finite) :
    {φ : B →+* κ | φ.comp ψ = g ∧ τ.comp φ = φ}.Finite := by
  classical
  let := ψ.toAlgebra
  let := g.toAlgebra
  have hft : Algebra.FiniteType R B := hψ
  obtain ⟨s, hs⟩ := hft.out
  refine Set.Finite.of_finite_image (f := fun φ : B →+* κ => fun a : s => φ a) ?_ ?_
  · refine (Set.Finite.pi (t := fun _ : s => {y : κ | τ y = y}) fun _ => hfin).subset ?_
    rintro _ ⟨φ, ⟨-, hφ⟩, rfl⟩
    rw [Set.mem_univ_pi]
    intro a
    exact RingHom.congr_fun hφ a
  · rintro φ₁ ⟨h₁, -⟩ φ₂ ⟨h₂, -⟩ h
    let f₁ : B →ₐ[R] κ := { φ₁ with commutes' := fun r => RingHom.congr_fun h₁ r }
    let f₂ : B →ₐ[R] κ := { φ₂ with commutes' := fun r => RingHom.congr_fun h₂ r }
    have h12 : f₁ = f₂ :=
      AlgHom.ext_of_adjoin_eq_top hs fun a ha => congrFun h ⟨a, ha⟩
    ext b
    exact DFunLike.congr_fun h12 b

/-- **Points fixed by a field endomorphism with finitely many fixed points.** Let `X` be a
quasi-compact scheme locally of finite type over `R`, and let `τ` be an endomorphism of a field `κ`
over `R` (`τ ∘ g = g`) whose fixed points form a finite set `F`. Then only finitely many `κ`-points
of `X` over `R` are fixed by `τ`.

`X` is covered by finitely many affine opens `Spec A_j`, with `A_j` finitely generated over `R`.
A `κ`-point lies in one of them and is given by a map `A_j → κ` over `R`, which takes values in
`F` if the point is fixed by `τ` (`finite_fixed_ringHom`). In other words, the fixed points are
the points over the finite field `F`, and a scheme of finite type over a finite field has finitely
many rational points. -/
theorem finite_fixed_specOver {R : Type} [CommRing R] (X : Over (Spec (.of R)))
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] {κ : Type} [Field κ] (g : R →+* κ)
    (τ : κ →+* κ) (hτ : τ.comp g = g) (hfin : {y : κ | τ y = y}.Finite) :
    {x : specOver g ⟶ X | specOverMap τ hτ ≫ x = x}.Finite := by
  classical
  have := QuasiCompact.compactSpace_of_compactSpace X.hom
  let 𝒰 := X.left.affineOpenCover
  obtain ⟨J, hJ⟩ := isCompact_univ.elim_finite_subcover (fun j => Set.range (𝒰.f j))
    (fun j => haveI := 𝒰.map_prop j; IsOpenImmersion.isOpen_range (𝒰.f j))
    (fun x _ => Set.mem_iUnion.mpr ⟨𝒰.idx x, 𝒰.covers x⟩)
  let ψ : ∀ j, CommRingCat.of R ⟶ 𝒰.X j := fun j => Spec.preimage (𝒰.f j ≫ X.hom)
  have hψ : ∀ j, (ψ j).hom.FiniteType := by
    intro j
    have := 𝒰.map_prop j
    rw [← HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType), Spec.map_preimage]
    infer_instance
  let S : ∀ j, Set (𝒰.X j ⟶ CommRingCat.of κ) := fun j =>
    {φ | φ.hom.comp (ψ j).hom = g ∧ τ.comp φ.hom = φ.hom}
  have hS : ∀ j, (S j).Finite := by
    intro j
    refine Set.Finite.of_finite_image
      (f := fun φ : 𝒰.X j ⟶ CommRingCat.of κ => (φ.hom : 𝒰.X j →+* κ))
      ((finite_fixed_ringHom (hψ j) g τ hfin).subset ?_) fun _ _ _ _ h => CommRingCat.hom_ext h
    rintro _ ⟨φ, hφ, rfl⟩
    exact hφ
  refine Set.Finite.of_finite_image (f := fun x => x.left) ?_
    (fun x _ y _ h => Over.OverMorphism.ext h)
  refine (Set.Finite.biUnion J.finite_toSet fun j _ =>
    (hS j).image fun φ => Spec.map φ ≫ 𝒰.f j).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨j, hj, hpt⟩ : ∃ j ∈ J,
      x.left (default : Spec (CommRingCat.of κ)) ∈ Set.range (𝒰.f j) := by
    have := hJ (Set.mem_univ (x.left (default : Spec (CommRingCat.of κ))))
    simpa using this
  have := 𝒰.map_prop j
  let : Unique (specOver g).left := inferInstanceAs (Unique (Spec (CommRingCat.of κ)))
  have hrange : Set.range x.left ⊆ Set.range (𝒰.f j) := by
    rintro _ ⟨y, rfl⟩
    rwa [Subsingleton.elim y default]
  set ℓ := IsOpenImmersion.lift (𝒰.f j) x.left hrange with hℓ_def
  have hℓ : ℓ ≫ 𝒰.f j = x.left := IsOpenImmersion.lift_fac _ _ _
  have hfix : Spec.map (CommRingCat.ofHom τ) ≫ x.left = x.left := congrArg (fun f => f.left) hx
  refine Set.mem_biUnion (x := j) hj ⟨Spec.preimage ℓ, ⟨?_, ?_⟩, ?_⟩
  · have h1 : ψ j ≫ Spec.preimage ℓ = CommRingCat.ofHom g := by
      apply Spec.map_injective
      rw [Spec.map_comp, Spec.map_preimage, Spec.map_preimage, ← Category.assoc, hℓ]
      exact Over.w x
    rw [← CommRingCat.hom_comp, h1, CommRingCat.hom_ofHom]
  · have h2 : Spec.map (CommRingCat.ofHom τ) ≫ ℓ = ℓ := by
      rw [← cancel_mono (𝒰.f j), Category.assoc, hℓ, hfix]
    have h3 : Spec.preimage ℓ ≫ CommRingCat.ofHom τ = Spec.preimage ℓ := by
      apply Spec.map_injective
      rw [Spec.map_comp, Spec.map_preimage, h2]
    rw [← CommRingCat.hom_ofHom τ, ← CommRingCat.hom_comp, h3]
  · change Spec.map (Spec.preimage ℓ) ≫ 𝒰.f j = x.left
    rw [Spec.map_preimage, hℓ]

/-- The `κ`-points of a good model fixed by an endomorphism `τ` of `κ` over `O` form a finite set
when the fixed field of `τ` is finite (`finite_fixed_specOver`). -/
theorem _root_.SAV.AbVar.GoodModel.finite_fixed_pointOf {k : Type} [Field k] {A : SAV.AbVar k}
    {O : ValuationSubring k} (𝒜 : A.GoodModel O) {κ : Type} [Field κ] (g : O →+* κ)
    (τ : κ →+* κ) (hτ : τ.comp g = g) (hfin : {y : κ | τ y = y}.Finite) :
    {x : 𝒜.PointOf g | 𝒜.pointMap τ hτ x = x}.Finite := by
  refine ((finite_fixed_specOver 𝒜.sch g τ hτ hfin).image Additive.ofMul).subset ?_
  intro x hx
  exact ⟨Additive.toMul x, congrArg Additive.toMul hx, rfl⟩

end SectionConjecture.Standard
