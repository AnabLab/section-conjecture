import SectionConjecture.PartI.ModelDisks
import SectionConjecture.Standard.NormalizationCurve

/-!
# A finite étale cover of a good model at the centre of a valuation (D4.2)

The geometric inputs of `exists_etaleGenerator_splits_of_etale` (D4.2, `SplitPullback.lean`,
#2328). Let `𝒳` be a good model over `𝒪_{ℂ_p}` of a curve with function field `F`, and `O_X` the
valuation of the generic point `ξ` of its special fibre (`GoodModel.IsSpecialFibreValuation`).

* `GoodModel.exists_extends_isClosed_of_ne`: a valuation subring `u ≠ O_X` of `F` over `𝒪_{ℂ_p}`
  has its centre at a closed point `x` of `𝒳`: the generic point extends to `Spec u → 𝒳`, which
  maps the closed point to `x`.
* `GoodModel.isAlgClosed_residueField_of_isClosed`: the residue field of `𝒳` at a closed point
  is algebraically closed, as it is `κ = 𝔽̄_p`.
* `exists_finite_etale_stalk`: for a finite étale `π : 𝒴 → 𝒳` that extends `Spec F_Y → Spec F`,
  the stalk `B = (π_* 𝒪_𝒴)_x` at a point `x` is a finite étale `𝒪_{𝒳,x}`-algebra with
  `B ⊗ F = F_Y`. Its algebraic part is `exists_finite_etale_of_isLocalization`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing TensorProduct

namespace SectionConjecture

variable {p : ℕ} [Fact p.Prime]

/-- **The value of a section at a point is that of its germ.** For `f : Spec F → Y` and a point
`y` that the point of `Spec F` specializes to, the value `evalAt f U h a` of a section `a` over an
open `U ∋ y` is the image of its germ at `y` under `Scheme.stalkTo f : 𝒪_{Y,y} → F`. -/
theorem Normalization.stalkTo_germ_eq_evalAt {F : Type} [Field F] {Y : Scheme.{0}}
    (f : Spec (.of F) ⟶ Y) {U : Y.Opens} (h : ⊤ ≤ f ⁻¹ᵁ U) {y : Y} (hy : f (closedPoint F) ⤳ y)
    (hyU : y ∈ U) (a : Γ(Y, U)) :
    (Scheme.stalkTo f hy).hom (Y.presheaf.germ U y hyU a) = Normalization.evalAt f U h a := by
  have e : Y.presheaf.germ U y hyU ≫ Scheme.stalkTo f hy =
      f.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (.of F)).hom := by
    rw [Scheme.stalkTo, TopCat.Presheaf.germ_stalkSpecializes_assoc,
      Scheme.germ_stalkClosedPointTo, Scheme.Hom.appLE, Category.assoc]
    rfl
  exact congr($(e).hom a)

namespace SmoothProjCurve.GoodModel

variable {F : Type} [Field F] [Algebra ℂ_[p] F] {X : SmoothProjCurve ℂ_[p]}

/-- **The centre of a valuation other than `O_X` is a closed point of `𝒳`** (draft §4,
`splitlocal.tex` l.141–143, the attachment points of the trees). Let `u ≠ O_X` be a valuation
subring of `F` over `𝒪_{ℂ_p}`. Then the generic point `Spec F → 𝒳` extends to a morphism
`l : Spec u → 𝒳` that maps the closed point to a closed point of `𝒳`.

Proof. As `𝒳` is proper over `𝒪_{ℂ_p}`, the valuative criterion gives `l`
(`exists_isCentre` does the same on the special fibre). Its closed point `x` lies in the special
fibre (`apply_closedPoint_of_extends`), and `x ≠ ξ`: a valuation subring with centre `ξ` is `O_X`
(`IsSpecialFibreMap.eq_of_apply_closedPoint_eq`). So `x` is closed
(`IsSpecialFibreMap.isClosed_singleton`). -/
theorem exists_extends_isClosed_of_ne {𝒳 : X.GoodModel (PadicComplexInt p)}
    {η : SAV.spec ℂ_[p] F ⟶ X.toOver} (hη : Flat η.left ∧ Mono η.left) {OX : OverInt p F}
    (hX : 𝒳.IsSpecialFibreValuation η OX) {u : OverInt p F} (hu : u ≠ OX) :
    ∃ l : Spec (.of u.1) ⟶ 𝒳.sch.left,
      Spec.map (CommRingCat.ofHom (algebraMap u.1 F)) ≫ l = 𝒳.genericPoint η ∧
      IsClosed ({l (closedPoint u.1)} : Set 𝒳.sch.left) := by
  obtain ⟨φ, hφ⟩ := (𝒳.isSpecialFibreValuation_iff η OX).mp hX
  -- the valuative criterion for the proper `𝒳 → Spec 𝒪_{ℂ_p}`
  have h1 : 𝒳.generic.inv.left ≫ Limits.pullback.snd 𝒳.sch.hom
      (Spec.map (CommRingCat.ofHom (algebraMap (PadicComplexInt p) ℂ_[p]))) = X.toOver.hom :=
    Over.w 𝒳.generic.inv
  have h2 : η.left ≫ X.toOver.hom = Spec.map (CommRingCat.ofHom (algebraMap ℂ_[p] F)) := Over.w η
  have hsq : 𝒳.genericPoint η ≫ 𝒳.sch.hom = Spec.map (CommRingCat.ofHom (algebraMap u.1 F)) ≫
      Spec.map (CommRingCat.ofHom (integralMap u.2)) := by
    rw [genericPoint, Category.assoc, Category.assoc, Limits.pullback.condition,
      reassoc_of% h1, reassoc_of% h2, ← Spec.map_comp, ← Spec.map_comp]
    rfl
  have hex : ValuativeCriterion.Existence 𝒳.sch.hom :=
    (UniversallyClosed.eq_valuativeCriterion ▸ (inferInstance : UniversallyClosed 𝒳.sch.hom)).1
  obtain ⟨⟨l, hl, -⟩⟩ := (hex
    { R := u.1
      K := F
      i₁ := 𝒳.genericPoint η
      i₂ := Spec.map (CommRingCat.ofHom (integralMap u.2))
      commSq := ⟨hsq⟩ }).exists_lift
  -- the centre is not the generic point `ξ` of the special fibre, as `u ≠ O_X`
  refine ⟨l, hl, hφ.isClosed_singleton hη (hφ.2.1 _ (apply_closedPoint_of_extends hl)) fun h ↦ ?_⟩
  exact hu (hφ.eq_of_apply_closedPoint_eq hl h)

/-- **The residue field of `𝒳` at a closed point is `κ = 𝔽̄_p`**, so it is algebraically closed
(the Nullstellensatz). The closed point lies over the closed point of `Spec 𝒪_{ℂ_p}`, and its
residue field is of finite type over `κ`, hence finite over `κ`, hence `κ`
(`exists_algHom_of_isClosed` on an affine chart). -/
theorem isAlgClosed_residueField_of_isClosed (𝒳 : X.GoodModel (PadicComplexInt p))
    {x : 𝒳.sch.left} (hx : IsClosed ({x} : Set 𝒳.sch.left)) :
    IsAlgClosed (ResidueField (𝒳.sch.left.presheaf.stalk x)) := by
  -- an affine chart `j : Spec S → 𝒳` at `x`, with `S` of finite type over `𝒪_{ℂ_p}`
  obtain ⟨S, _, _, j, _, n, _, _, _, hj, y, hy⟩ := exists_openImmersion_isStandardEtale p X 𝒳 x
  have : Algebra.FiniteType (PadicComplexInt p) S :=
    Algebra.FiniteType.trans (S := MvPolynomial (Fin n) (PadicComplexInt p)) inferInstance
      inferInstance
  -- the Nullstellensatz: `ψ : S → κ` is onto, with kernel `y`
  obtain ⟨ψ, hψ⟩ := exists_algHom_of_isClosed p X 𝒳 j hj x hx y hy
  have hsurj : Function.Surjective ψ.toRingHom := fun c ↦ by
    obtain ⟨a, rfl⟩ := residue_surjective c
    exact ⟨algebraMap _ S a, ψ.commutes a⟩
  have hker : RingHom.ker ψ.toRingHom = y.asIdeal := Ideal.ext fun s ↦ hψ s
  have : y.asIdeal.IsMaximal := hker ▸ RingHom.ker_isMaximal_of_surjective _ hsurj
  -- `κ(x) ≅ κ(y) ≅ S/y ≅ κ`
  let _ : Field (S ⧸ y.asIdeal) := Ideal.Quotient.field _
  have : IsAlgClosed (S ⧸ y.asIdeal) := IsAlgClosed.of_ringEquiv _ _
    ((Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)).symm
  have : IsAlgClosed y.asIdeal.ResidueField := IsAlgClosed.of_ringEquiv _ _
    (RingEquiv.ofBijective _ y.asIdeal.bijective_algebraMap_quotient_residueField)
  have : IsAlgClosed ((Spec (.of S)).residueField y) := IsAlgClosed.of_ringEquiv _ _
    (Scheme.Spec.residueFieldIso (.of S) y).commRingCatIsoToRingEquiv.symm
  subst hy
  exact IsAlgClosed.of_ringEquiv _ _ (asIso (j.residueFieldMap y)).commRingCatIsoToRingEquiv.symm

/-- **The generic point of a good model is a flat monomorphism** if `η : Spec F → X` is one: it is
`η` followed by the generic fibre `X → 𝒳`, a base change of the flat monomorphism
`Spec ℂ_p → Spec 𝒪_{ℂ_p}` (a localization). -/
theorem flat_mono_genericPoint (𝒳 : X.GoodModel (PadicComplexInt p))
    (η : SAV.spec ℂ_[p] F ⟶ X.toOver) (hη : Flat η.left ∧ Mono η.left) :
    Flat (𝒳.genericPoint η) ∧ Mono (𝒳.genericPoint η) := by
  obtain ⟨_, _⟩ := hη
  let O := PadicComplexInt p
  let ι := Spec.map (CommRingCat.ofHom (algebraMap O ℂ_[p]))
  have : Module.Flat O ℂ_[p] := IsLocalization.flat ℂ_[p] (nonZeroDivisors O)
  have : Flat ι := Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  have : Epi (CommRingCat.ofHom (algebraMap O ℂ_[p])) := CommRingCat.epi_iff_epi.mpr inferInstance
  have : Mono ι := Functor.map_mono Scheme.Spec (CommRingCat.ofHom (algebraMap O ℂ_[p])).op
  have : IsIso 𝒳.generic.inv.left := inferInstanceAs (IsIso ((Over.forget _).map 𝒳.generic.inv))
  exact ⟨by unfold genericPoint; infer_instance, by unfold genericPoint; infer_instance⟩

end SmoothProjCurve.GoodModel

/-- **A finite étale algebra over a localization, and its generic fibre** (the algebra in
`exists_finite_etale_stalk`). Let `A → B₀` be finite étale, `A_𝔭` the localization of `A` at a
prime `𝔭`, `F` the fraction field of `A_𝔭` and `F_Y` that of `B₀`, with `A → A_𝔭 → F → F_Y` and
`A → B₀ → F_Y` equal. Then `B = A_𝔭 ⊗_A B₀` is a finite étale `A_𝔭`-algebra with a map
`ι : B → F_Y` over `A_𝔭`, whose image spans `F_Y` over `F`, and `[F_Y : F]` is the rank of `B`.

Proof. `B` is the localization of `B₀` at `A ∖ 𝔭`, so `ι` is injective. The `F`-algebra
generated by `ι(B)` is algebraic over `F`, so it is a field; it contains `B₀`, so it is the
fraction field `F_Y` of `B₀`, and it is the `F`-span of the multiplicative set `ι(B)`. `B` is free
over the local ring `A_𝔭`, and `ι` maps a basis of `B` to a family that spans `F_Y` over `F` and
stays linearly independent over `F = Frac A_𝔭`. -/
theorem exists_finite_etale_of_isLocalization {A Ax B₀ F FY : Type} [CommRing A] [CommRing Ax]
    [CommRing B₀] [Field F] [Field FY] [Algebra A Ax] [Algebra A B₀] [Algebra Ax F] [Algebra F FY]
    [Algebra Ax FY] [IsScalarTower Ax F FY] [Algebra A FY] [IsScalarTower A Ax FY] [Algebra B₀ FY]
    [IsScalarTower A B₀ FY] [Module.Finite A B₀] [Algebra.Etale A B₀] [IsFractionRing Ax F]
    [IsFractionRing B₀ FY] (P : Ideal A) [P.IsPrime] [IsLocalization.AtPrime Ax P] :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra Ax B) (_ : Module.Finite Ax B)
      (_ : Algebra.Etale Ax B) (ι : B →+* FY), (∀ a, ι (algebraMap Ax B a) = algebraMap Ax FY a) ∧
      Submodule.span F (Set.range ι) = ⊤ ∧ Module.finrank F FY = Module.finrank Ax B := by
  have := IsLocalization.AtPrime.isLocalRing Ax P
  have : IsDomain Ax := (IsFractionRing.injective Ax F).isDomain
  let ι := AlgHom.liftEquiv A Ax B₀ FY (IsScalarTower.toAlgHom A B₀ FY)
  have hι1 : ∀ b, ι (1 ⊗ₜ b) = algebraMap B₀ FY b := fun b ↦ by
    simp [ι]
  -- `ι` is injective, as `A_𝔭 ⊗ B₀` is the localization of `B₀` at `A ∖ 𝔭`
  have hinj : Function.Injective ι := by
    let f := TensorProduct.mk A Ax B₀ 1
    have hb : IsLocalizedModule P.primeCompl f :=
      (isLocalizedModule_iff_isBaseChange _ _ _).mpr (TensorProduct.isBaseChange _ _ _)
    refine (injective_iff_map_eq_zero ι).mpr fun z hz ↦ ?_
    obtain ⟨⟨b, s⟩, hbs⟩ := IsLocalizedModule.surj P.primeCompl f z
    have hs : IsUnit (algebraMap A Ax s) := IsLocalization.map_units _ s
    have h1 : ι (f b) = 0 := by
      rw [← hbs, Submonoid.smul_def, ← algebraMap_smul Ax, map_smul, hz, smul_zero]
    have h0 : algebraMap B₀ FY b = 0 := (hι1 b).symm.trans h1
    have hsz : (s : A) • z = 0 := by
      rw [← Submonoid.smul_def, hbs, IsFractionRing.injective _ FY (h0.trans (map_zero _).symm),
        map_zero]
    rwa [← algebraMap_smul Ax, hs.smul_eq_zero] at hsz
  -- `ι(B)` spans `F_Y` over `F`: `F[ι(B)]` is a field that contains `B₀`, and `F_Y = Frac B₀`
  have hcl : ∀ z ∈ Submonoid.closure (Set.range ι), z ∈ Set.range ι := fun z hz ↦
    Submonoid.closure_induction (fun _ h ↦ h) ⟨1, map_one ι⟩
      (fun _ _ _ _ ⟨a, ha⟩ ⟨b, hb⟩ ↦ ⟨a * b, by rw [map_mul, ha, hb]⟩) hz
  have hle : ∀ w ∈ Algebra.adjoin F (Set.range ι), w ∈ Submodule.span F (Set.range ι) := by
    intro w hw
    rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span] at hw
    exact Submodule.span_le.mpr (fun z hz ↦ Submodule.subset_span (hcl z hz)) hw
  have hspan : Submodule.span F (Set.range ι) = ⊤ := by
    refine eq_top_iff.mpr fun y _ ↦ hle _ ?_
    obtain ⟨b, c, -, rfl⟩ := IsFractionRing.div_surjective (A := B₀) y
    have hW : ∀ z, ι z ∈ Algebra.adjoin F (Set.range ι) := fun z ↦
      Algebra.subset_adjoin ⟨z, rfl⟩
    have halg : IsAlgebraic F (ι (1 ⊗ₜ c)) :=
      ((Algebra.IsIntegral.isIntegral (R := Ax) (1 ⊗ₜ c : Ax ⊗[A] B₀)).map ι).tower_top.isAlgebraic
    have hinv := Subalgebra.inv_mem_of_algebraic _ (x := ⟨_, hW (1 ⊗ₜ c)⟩) halg
    rw [div_eq_mul_inv, ← hι1, ← hι1]
    exact Subalgebra.mul_mem _ (hW _) hinv
  -- `[F_Y : F]` is the rank of the free `A_𝔭`-module `B`
  have : Module.Free Ax (Ax ⊗[A] B₀) := Module.free_of_flat_of_isLocalRing
  let bB := Module.Free.chooseBasis Ax (Ax ⊗[A] B₀)
  have hli : LinearIndependent F (ι ∘ bB) :=
    (LinearIndependent.iff_fractionRing Ax F).mp
      (bB.linearIndependent.map' ι.toLinearMap (LinearMap.ker_eq_bot.mpr hinj))
  have hsp : ⊤ ≤ Submodule.span F (Set.range (ι ∘ bB)) := by
    rw [← hspan, Submodule.span_le]
    rintro _ ⟨z, rfl⟩
    rw [← bB.sum_repr z, map_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [map_smul, ← algebraMap_smul F]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  refine ⟨_, _, _, inferInstance, inferInstance, ι.toRingHom, fun a ↦ ι.commutes a, hspan, ?_⟩
  rw [Module.finrank_eq_card_basis (Module.Basis.mk hli hsp),
    Module.finrank_eq_card_chooseBasisIndex]

variable {F : Type} [Field F] [Algebra ℂ_[p] F] {FY : Type} [Field FY] [Algebra ℂ_[p] FY]
  [Algebra F FY] {X : SmoothProjCurve ℂ_[p]} {𝒳 : X.GoodModel (PadicComplexInt p)}
  {η : SAV.spec ℂ_[p] F ⟶ X.toOver}
  {Y : SmoothProjCurve ℂ_[p]} {𝒴 : Y.GoodModel (PadicComplexInt p)}
  {ηY : SAV.spec ℂ_[p] FY ⟶ Y.toOver}

/-- **The stalk of a finite étale cover of `𝒳`** (draft §4, `splitlocal.tex` l.136–143: "Pull
back the regular model along the finite étale map `𝒴_n → 𝒳`"; the proof of D4.2).

Let `π : 𝒴 → 𝒳` be a finite étale map of good models over `𝒪_{ℂ_p}` that extends the map of
generic points `Spec F_Y → Spec F`, and `x` a point of `𝒳`. Then the stalk `B = (π_* 𝒪_𝒴)_x`
is a finite étale `𝒪_{𝒳,x}`-algebra, with a ring map `ι : B → F_Y` (restriction to the generic
point of `𝒴`) over `𝒪_{𝒳,x} → F`, and `F ⊗_{𝒪_{𝒳,x}} B → F_Y` is an isomorphism: `ι(B)` spans
`F_Y` over `F`, and `[F_Y : F]` is the rank of `B`.

Proof. Let `U = Spec A` be an affine open of `𝒳` that contains `x`, hence the generic point. As
`π` is finite, `V = π⁻¹(U) = Spec B₀` with `A → B₀` finite and étale. `𝒳` and `𝒴` are integral
(`isIntegral_sch`), so `F` and `F_Y` are the fraction fields of `A` and `B₀`
(`Normalization.isFractionRing_evalAt`), and `𝒪_{𝒳,x}` is the localization of `A` at the prime
of `x`. So `exists_finite_etale_of_isLocalization` applies to `B = 𝒪_{𝒳,x} ⊗_A B₀`. -/
theorem exists_finite_etale_stalk (hη : Flat η.left ∧ Mono η.left)
    (hηY : Flat ηY.left ∧ Mono ηY.left) (π : 𝒴.sch ⟶ 𝒳.sch) [IsFinite π.left] [Etale π.left]
    (hπ : 𝒴.genericPoint ηY ≫ π.left =
      Spec.map (CommRingCat.ofHom (algebraMap F FY)) ≫ 𝒳.genericPoint η)
    (x : 𝒳.sch.left) (hx : 𝒳.genericPoint η (closedPoint F) ⤳ x) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra (𝒳.sch.left.presheaf.stalk x) B)
      (_ : Module.Finite (𝒳.sch.left.presheaf.stalk x) B)
      (_ : Algebra.Etale (𝒳.sch.left.presheaf.stalk x) B) (ι : B →+* FY),
      (∀ a, ι (algebraMap _ B a) =
        algebraMap F FY ((Scheme.stalkTo (𝒳.genericPoint η) hx).hom a)) ∧
      Submodule.span F (Set.range ι) = ⊤ ∧
      Module.finrank F FY = Module.finrank (𝒳.sch.left.presheaf.stalk x) B := by
  obtain ⟨_, _⟩ := SmoothProjCurve.GoodModel.flat_mono_genericPoint 𝒳 η hη
  obtain ⟨_, _⟩ := SmoothProjCurve.GoodModel.flat_mono_genericPoint 𝒴 ηY hηY
  have := isIntegral_sch p X 𝒳
  have := isIntegral_sch p Y 𝒴
  -- an affine open `U ∋ x` of `𝒳` and its preimage `V`, which contain the generic points
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    𝒳.sch.left.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have hgU : 𝒳.genericPoint η (closedPoint F) ∈ U := hx.mem_open U.isOpen hxU
  have hUtop : ⊤ ≤ 𝒳.genericPoint η ⁻¹ᵁ U :=
    (Scheme.preimage_eq_top_of_closedPoint_mem _ hgU).ge
  have hpt : (𝒴.genericPoint ηY ≫ π.left) (closedPoint FY) =
      𝒳.genericPoint η (closedPoint F) := by
    rw [hπ]
    exact congrArg (𝒳.genericPoint η) (Subsingleton.elim _ _)
  have hV : IsAffineOpen (π.left ⁻¹ᵁ U) := hU.preimage π.left
  have hgV : 𝒴.genericPoint ηY (closedPoint FY) ∈ π.left ⁻¹ᵁ U := by
    change (𝒴.genericPoint ηY ≫ π.left) (closedPoint FY) ∈ U
    rw [hpt]
    exact hgU
  have hVtop : ⊤ ≤ 𝒴.genericPoint ηY ⁻¹ᵁ (π.left ⁻¹ᵁ U) :=
    (Scheme.preimage_eq_top_of_closedPoint_mem _ hgV).ge
  have : Nonempty U := ⟨⟨x, hxU⟩⟩
  have : Nonempty (π.left ⁻¹ᵁ U) := ⟨⟨_, hgV⟩⟩
  -- the rings `A = Γ(𝒳, U)`, `B₀ = Γ(𝒴, V)` and `A_x = 𝒪_{𝒳,x}`
  let : Algebra Γ(𝒳.sch.left, U) Γ(𝒴.sch.left, π.left ⁻¹ᵁ U) := (π.left.app U).hom.toAlgebra
  let : Algebra Γ(𝒳.sch.left, U) (𝒳.sch.left.presheaf.stalk x) :=
    TopCat.Presheaf.algebra_section_stalk 𝒳.sch.left.presheaf ⟨x, hxU⟩
  have hloc := hU.isLocalization_stalk ⟨x, hxU⟩
  have : Module.Finite Γ(𝒳.sch.left, U) Γ(𝒴.sch.left, π.left ⁻¹ᵁ U) := by
    refine RingHom.finite_iff_isIntegral_and_finiteType.mpr ⟨π.left.isIntegral_app U hU, ?_⟩
    have := HasRingHomProperty.appLE (P := @LocallyOfFiniteType) π.left inferInstance ⟨U, hU⟩
      ⟨_, hV⟩ le_rfl
    rwa [← Scheme.Hom.app_eq_appLE] at this
  have : Algebra.Etale Γ(𝒳.sch.left, U) Γ(𝒴.sch.left, π.left ⁻¹ᵁ U) := by
    have := HasRingHomProperty.appLE (P := @Etale) π.left inferInstance ⟨U, hU⟩ ⟨_, hV⟩ le_rfl
    rwa [← Scheme.Hom.app_eq_appLE] at this
  -- `F` and `F_Y` as algebras over them
  let : Algebra (𝒳.sch.left.presheaf.stalk x) F :=
    (Scheme.stalkTo (𝒳.genericPoint η) hx).hom.toAlgebra
  let : Algebra (𝒳.sch.left.presheaf.stalk x) FY :=
    ((algebraMap F FY).comp (Scheme.stalkTo (𝒳.genericPoint η) hx).hom).toAlgebra
  have : IsScalarTower (𝒳.sch.left.presheaf.stalk x) F FY := .of_algebraMap_eq fun _ ↦ rfl
  let : Algebra Γ(𝒳.sch.left, U) F := (Normalization.evalAt (𝒳.genericPoint η) U hUtop).toAlgebra
  have : IsScalarTower Γ(𝒳.sch.left, U) (𝒳.sch.left.presheaf.stalk x) F :=
    .of_algebraMap_eq fun a ↦ (Normalization.stalkTo_germ_eq_evalAt _ hUtop hx hxU a).symm
  let : Algebra Γ(𝒳.sch.left, U) FY :=
    ((algebraMap F FY).comp (algebraMap Γ(𝒳.sch.left, U) F)).toAlgebra
  have : IsScalarTower Γ(𝒳.sch.left, U) F FY := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower Γ(𝒳.sch.left, U) (𝒳.sch.left.presheaf.stalk x) FY :=
    .of_algebraMap_eq fun a ↦ congrArg (algebraMap F FY)
      (IsScalarTower.algebraMap_apply Γ(𝒳.sch.left, U) (𝒳.sch.left.presheaf.stalk x) F a)
  have : IsFractionRing Γ(𝒳.sch.left, U) F :=
    Normalization.isFractionRing_evalAt (𝒳.genericPoint η) hU hUtop
  have : IsFractionRing (𝒳.sch.left.presheaf.stalk x) F :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization
      (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl _ _
  let : Algebra Γ(𝒴.sch.left, π.left ⁻¹ᵁ U) FY :=
    (Normalization.evalAt (𝒴.genericPoint ηY) _ hVtop).toAlgebra
  have : IsFractionRing Γ(𝒴.sch.left, π.left ⁻¹ᵁ U) FY :=
    Normalization.isFractionRing_evalAt (𝒴.genericPoint ηY) hV hVtop
  -- `Γ(V) → F_Y` lies over `Γ(U) → F → F_Y`, as `π` extends `Spec F_Y → Spec F`
  have hcomm : ∀ a, Normalization.evalAt (𝒴.genericPoint ηY) _ hVtop ((π.left.app U).hom a) =
      algebraMap F FY (Normalization.evalAt (𝒳.genericPoint η) U hUtop a) := fun a ↦ by
    have h1 : (𝒴.genericPoint ηY ≫ π.left) (closedPoint FY) ⤳ x := hpt ▸ hx
    have e := Scheme.stalkTo_comp_eq_of_comp_eq (g := RingHom.id FY) (g' := algebraMap F FY)
      (by rw [CommRingCat.ofHom_id, Spec.map_id, Category.id_comp, hπ]) h1 hx
    have e' := congr($(e).hom (𝒳.sch.left.presheaf.germ U x hxU a))
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp, Function.comp_apply,
      RingHom.id_apply] at e'
    rw [Normalization.stalkTo_germ_eq_evalAt _ (U := U) hVtop h1 hxU,
      Normalization.stalkTo_germ_eq_evalAt _ hUtop hx hxU] at e'
    exact (Normalization.evalAt_comp (𝒴.genericPoint ηY) π.left U hVtop a).symm.trans e'
  have : IsScalarTower Γ(𝒳.sch.left, U) Γ(𝒴.sch.left, π.left ⁻¹ᵁ U) FY :=
    .of_algebraMap_eq fun a ↦ (hcomm a).symm
  exact exists_finite_etale_of_isLocalization (B₀ := Γ(𝒴.sch.left, π.left ⁻¹ᵁ U)) (F := F)
    (hU.primeIdealOf ⟨x, hxU⟩).asIdeal

end SectionConjecture
