import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree
import SectionConjecture.PartI.SplitNear.EtaleTower
import SectionConjecture.PartI.SplitPullback
import SectionConjecture.Standard.EtaleMonogenic

/-!
# Étale generators from a finite étale cover of a proper model

The input `het` of D4 (`exists_residueCurves_pullback`): an étale generator of the function field
of `D_{χ,n} = D_χ ×_X Y_n` over that of `D_χ` at a valuation (`splitlocal.tex` l.136–141,
`SplitPieces.exists_etaleGenerator_of_isPullback`).

* `infinite_residueField_comap`: the residue field of `w ∩ F_E` is infinite, for a type-II
  valuation `w` defined over `E`.
* `isPushout_of_isPushout`: if `L ⊗_k K₁ = M` for fields, and `k ⊆ L₀ ⊆ L`, then the subfield
  `M₀ = L₀ K₁` of `M` is `L₀ ⊗_k K₁`.
* `exists_etaleGenerator_of_isPushout`, `exists_etaleGenerator_of_isPullback_spec`: a finite étale
  cover `𝒴 → 𝒳`, pulled back to a valuation ring `A` of `L₀` with infinite residue field, gives an
  étale generator at `A` of `M₀` when `Spec M₀ = Spec L₀ ×_𝒳 𝒴`.
* `exists_extends_of_isProper`: the valuative criterion for the generic point of a valuation ring.
* `exists_cover_isPullback`: `Y_n → X` is the base change of a finite étale `𝒴_n → 𝒳` over `𝒪_K`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing Polynomial TensorProduct

namespace SectionConjecture.SplitPieces.EtaleGeneratorPullback

/-! ### The residue field -/

/-- If `w` is a type-II valuation of `F` defined over `E` (`Standard.IsDefinedOver`), the residue
field of `w ∩ F_E` is infinite: its image generates `κ(w)`, which is transcendental over
`κ = 𝔽̄_p`. -/
theorem infinite_residueField_comap {p : ℕ} [Fact p.Prime] {k : Type} [Field k]
    [Algebra k ℂ_[p]] {E : IntermediateField k ℂ_[p]} {FE : Type} [Field FE] [Algebra E FE]
    {F : Type} [Field F] [Algebra ℂ_[p] F] [Algebra FE F] [IsScalarTower E FE F]
    (w : OverInt p F) (hw : TauCeti.IsFunctionField (κ p) (ResidueField w.1))
    (hdef : Standard.IsDefinedOver E FE w.1 w.2) :
    Infinite (ResidueField (w.1.comap (algebraMap FE F))) := by
  by_contra hinf
  rw [not_infinite_iff_finite] at hinf
  let A := w.1.comap (algebraMap FE F)
  let φ : A →+* w.1 := integralMap (rfl : w.1.comap (algebraMap FE F) = A)
  have : IsLocalHom φ := EtaleExtension.isLocalHom_integralMap rfl
  obtain ⟨t, ht⟩ := hw.exists_transcendental
  refine ht ?_
  have hS : ∀ y ∈ {y : ResidueField w.1 | ∃ x : FE, ∃ hx : algebraMap FE F x ∈ w.1,
      residue w.1 ⟨algebraMap FE F x, hx⟩ = y}, IsIntegral (κ p) y := by
    rintro _ ⟨x, hx, rfl⟩
    have h1 : residue w.1 ⟨algebraMap FE F x, hx⟩ =
        ResidueField.map φ (residue A ⟨x, hx⟩) := (ResidueField.map_residue φ ⟨x, hx⟩).symm
    rw [h1]
    refine IsAlgebraic.isIntegral ?_
    by_cases h0 : residue A ⟨x, hx⟩ = 0
    · rw [h0, map_zero]
      exact isAlgebraic_zero
    · obtain ⟨n, hn, hpow⟩ := (isOfFinOrder_of_finite (Units.mk0 _ h0)).exists_pow_eq_one
      have hpow' : (residue A ⟨x, hx⟩) ^ n = 1 := by
        simpa using congrArg Units.val hpow
      refine ⟨X ^ n - 1, (monic_X_pow_sub_C 1 hn.ne').ne_zero, ?_⟩
      rw [map_sub, map_pow, aeval_X, map_one, ← map_pow, hpow', map_one, sub_self]
  have h2 : Algebra.IsAlgebraic (κ p) (IntermediateField.adjoin (κ p)
      {y : ResidueField w.1 | ∃ x : FE, ∃ hx : algebraMap FE F x ∈ w.1,
        residue w.1 ⟨algebraMap FE F x, hx⟩ = y}) := IntermediateField.isAlgebraic_adjoin hS
  have ht' : t ∈ IntermediateField.adjoin (κ p)
      {y : ResidueField w.1 | ∃ x : FE, ∃ hx : algebraMap FE F x ∈ w.1,
        residue w.1 ⟨algebraMap FE F x, hx⟩ = y} := by
    rw [show IntermediateField.adjoin (κ p) _ = ⊤ from hdef.2]
    trivial
  exact (h2.isAlgebraic ⟨t, ht'⟩).algHom (IntermediateField.val _)

/-! ### Fields -/

/-- A ring map `A → C` from a field with values in the image of a field `B → C` factors through
`B`. -/
theorem exists_ringHom_comp_eq {A B C : Type*} [Field A] [Field B] [Field C] (f : A →+* C)
    (i : B →+* C) (h : ∀ a, f a ∈ Set.range i) : ∃ ψ : A →+* B, i.comp ψ = f := by
  refine ⟨(RingEquiv.ofBijective i.rangeRestrict
    ⟨i.rangeRestrict.injective, i.rangeRestrict_surjective⟩).symm.toRingHom.comp
      (f.codRestrict i.range h), RingHom.ext fun a ↦ ?_⟩
  exact congrArg Subtype.val ((RingEquiv.ofBijective i.rangeRestrict
    ⟨i.rangeRestrict.injective, i.rangeRestrict_surjective⟩).apply_symm_apply
      (f.codRestrict i.range h a))

/-- Let `M = L ⊗_k K₁` for fields with `K₁/k` finite, let `k ⊆ L₀ ⊆ L`, and let `M₀ ⊆ M` be a field
containing `K₁` and `L₀` and contained in the field that they generate. Then `M₀ = L₀ ⊗_k K₁`. -/
theorem isPushout_of_isPushout {k L₀ L K₁ M₀ M : Type*} [Field k] [Field L₀] [Field L] [Field K₁]
    [Field M₀] [Field M] [Algebra k L₀] [Algebra k L] [Algebra L₀ L] [IsScalarTower k L₀ L]
    [Algebra k K₁] [Algebra k M] [Algebra L M] [Algebra K₁ M] [IsScalarTower k L M]
    [IsScalarTower k K₁ M] [Algebra L₀ M₀] [Algebra K₁ M₀] [Algebra k M₀] [Algebra M₀ M]
    [Algebra L₀ M] [IsScalarTower L₀ L M] [IsScalarTower L₀ M₀ M] [IsScalarTower K₁ M₀ M]
    [IsScalarTower k L₀ M₀] [IsScalarTower k K₁ M₀] [Module.Finite k K₁]
    [h : Algebra.IsPushout k L K₁ M]
    (hgen : Set.range (algebraMap M₀ M) ⊆
      (Subfield.closure (Set.range (algebraMap L₀ M) ∪ Set.range (algebraMap K₁ M)) : Set M)) :
    Algebra.IsPushout k L₀ K₁ M₀ := by
  let g : L₀ ⊗[k] K₁ →ₐ[L₀] M₀ :=
    Algebra.TensorProduct.lift (Algebra.ofId L₀ M₀) (IsScalarTower.toAlgHom k K₁ M₀)
      fun _ _ ↦ Commute.all _ _
  have hg (a : L₀) (b : K₁) : g (a ⊗ₜ b) = algebraMap L₀ M₀ a * algebraMap K₁ M₀ b := by
    simp [g, Algebra.ofId_apply]
  -- injective: `L₀ ⊗ K₁ → L ⊗ K₁ = M` is
  have hinj : Function.Injective g := by
    let j : L₀ ⊗[k] K₁ →ₗ[k] L ⊗[k] K₁ :=
      (IsScalarTower.toAlgHom k L₀ L).toLinearMap.rTensor K₁
    have hj : Function.Injective j :=
      Module.Flat.rTensor_preserves_injective_linearMap _ (algebraMap L₀ L).injective
    have hcomp : ∀ x, algebraMap M₀ M (g x) = h.out.equiv (j x) := fun x ↦ by
      induction x with
      | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
      | tmul a b =>
        rw [hg, map_mul, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
        change _ = h.out.equiv (algebraMap L₀ L a ⊗ₜ b)
        rw [IsBaseChange.equiv_tmul, Algebra.smul_def, ← IsScalarTower.algebraMap_apply]
        rfl
    intro x y hxy
    refine hj (h.out.equiv.injective ?_)
    rw [← hcomp, ← hcomp, hxy]
  -- surjective: the image is a field
  have hsurj : Function.Surjective g := by
    let T := g.range
    have : Module.Finite L₀ T := Module.Finite.range g.toLinearMap
    have hT : IsField T := isField_of_isIntegral_of_isField' (Field.toIsField L₀)
    let T' : Subfield M₀ := { T with
      neg_mem' := fun hx ↦ T.neg_mem hx
      inv_mem' := fun x hx ↦ by
        by_cases h0 : x = 0
        · rw [h0, inv_zero]
          exact T.zero_mem
        · obtain ⟨y, hy⟩ := hT.mul_inv_cancel (a := (⟨x, hx⟩ : T)) fun h' ↦
            h0 (congrArg Subtype.val h')
          have hy' : x * y = 1 := congrArg Subtype.val hy
          rw [inv_eq_of_mul_eq_one_right hy']
          exact y.2 }
    have hle : Subfield.closure (Set.range (algebraMap L₀ M) ∪ Set.range (algebraMap K₁ M)) ≤
        T'.map (algebraMap M₀ M) := by
      rw [Subfield.closure_le]
      rintro _ (⟨a, rfl⟩ | ⟨b, rfl⟩)
      · exact ⟨algebraMap L₀ M₀ a, ⟨a ⊗ₜ 1, (hg a 1).trans (by simp)⟩,
          (IsScalarTower.algebraMap_apply L₀ M₀ M a).symm⟩
      · exact ⟨algebraMap K₁ M₀ b, ⟨1 ⊗ₜ b, (hg 1 b).trans (by simp)⟩,
          (IsScalarTower.algebraMap_apply K₁ M₀ M b).symm⟩
    intro x
    obtain ⟨y, hy, hyx⟩ := hle (hgen ⟨x, rfl⟩)
    exact (algebraMap M₀ M).injective hyx ▸ hy
  rw [Algebra.isPushout_iff]
  refine IsBaseChange.of_equiv (LinearEquiv.ofBijective g.toLinearMap ⟨hinj, hsurj⟩) fun x ↦ ?_
  exact (hg 1 x).trans (by simp)

/-- If `M₀ = L₀ ⊗_k K₁` and `M = L ⊗_k K₁`, then a primitive element of `M₀/L₀` is one of `M/L`,
and the degrees are equal. -/
theorem adjoin_eq_top_and_finrank_eq {k L₀ L K₁ M₀ M : Type*} [Field k] [Field L₀] [Field L]
    [Field K₁] [Field M₀] [Field M] [Algebra k L₀] [Algebra k L] [Algebra k K₁] [Algebra k M]
    [Algebra L M] [Algebra K₁ M] [IsScalarTower k L M] [IsScalarTower k K₁ M] [Algebra L₀ M₀]
    [Algebra K₁ M₀] [Algebra k M₀] [Algebra M₀ M] [Algebra L₀ L] [Algebra L₀ M]
    [IsScalarTower L₀ L M] [IsScalarTower L₀ M₀ M] [IsScalarTower K₁ M₀ M]
    [IsScalarTower k L₀ M₀] [IsScalarTower k K₁ M₀]
    [h₀ : Algebra.IsPushout k L₀ K₁ M₀] [h : Algebra.IsPushout k L K₁ M] (pb : PowerBasis L₀ M₀) :
    IntermediateField.adjoin L {algebraMap M₀ M pb.gen} = ⊤ ∧ Module.finrank L M = pb.dim := by
  refine ⟨eq_top_iff.mpr fun x hx ↦ ?_, ?_⟩
  · clear hx
    induction x using h.out.inductionOn with
    | tmul y =>
      have hy : algebraMap K₁ M₀ y ∈ Algebra.adjoin L₀ {pb.gen} :=
        pb.adjoin_gen_eq_top ▸ Algebra.mem_top
      rw [Algebra.adjoin_singleton_eq_range_aeval] at hy
      obtain ⟨Q, hQ⟩ := hy
      change algebraMap K₁ M y ∈ _
      rw [IsScalarTower.algebraMap_apply K₁ M₀ M, ← hQ]
      change algebraMap M₀ M (aeval pb.gen Q) ∈ _
      rw [← aeval_algebraMap_apply, ← aeval_map_algebraMap L]
      exact IntermediateField.algebra_adjoin_le_adjoin L _
        (aeval_mem_adjoin_singleton L (algebraMap M₀ M pb.gen))
    | smul c y hy => exact IntermediateField.smul_mem _ hy
    | add y z hy hz => exact add_mem hy hz
  · rw [← pb.finrank, ← h.out.equiv.finrank_eq, ← h₀.out.equiv.finrank_eq,
      Module.finrank_baseChange, Module.finrank_baseChange]

/-! ### The étale generator -/

/-- A finite étale algebra `C` over a valuation ring `A` of `K` with infinite residue field gives
an étale generator at `A` of `L = K ⊗_A C`, if this is a field. -/
theorem exists_etaleGenerator_of_isPushout {K : Type*} [Field K] (A : ValuationSubring K)
    [Infinite (ResidueField A)] {C : Type*} [CommRing C] [Algebra A C] [Module.Finite A C]
    [Algebra.Etale A C] {L : Type*} [Field L] [Algebra K L] [Algebra A L] [IsScalarTower A K L]
    [Algebra C L] [IsScalarTower A C L] [h : Algebra.IsPushout A K C L] :
    Nonempty (EtaleGenerator A L) := by
  obtain ⟨pb, P, hmon, hdeg, hroot, hsep⟩ := Standard.exists_powerBasis_of_etale (A := A) (B := C)
  refine ⟨⟨⟨algebraMap C L pb.gen, pb.dim, h.out.basis pb.basis, fun i ↦ ?_⟩, P, hmon, ?_, hdeg,
    hsep⟩⟩
  · rw [IsBaseChange.basis_apply, pb.basis_eq_pow, ← map_pow]
    rfl
  · change aeval (algebraMap C L pb.gen) (P.map (algebraMap A K)) = 0
    rw [aeval_map_algebraMap, aeval_algebraMap_apply, hroot, map_zero]

/-- **An étale generator from a finite étale cover of schemes.** Let `f : 𝒴 → 𝒳` be finite étale
and `l : Spec A → 𝒳` a morphism from a valuation ring `A` of `K` with infinite residue field. If
`Spec K ×_𝒳 𝒴` is `Spec L` for a field `L`, then `L/K` has an étale generator at `A`: the pullback
of `f` to `Spec A` is `Spec C` with `C` finite étale over `A`, and `L = K ⊗_A C`. -/
theorem exists_etaleGenerator_of_isPullback_spec {K L : Type} [Field K] [Field L] [Algebra K L]
    (A : ValuationSubring K) [Infinite (ResidueField A)] {𝒳 𝒴 : Scheme.{0}} (f : 𝒴 ⟶ 𝒳)
    [IsFinite f] [Etale f] (l : Spec (.of A) ⟶ 𝒳) (u : Spec (.of L) ⟶ 𝒴)
    (h : IsPullback u (Spec.map (CommRingCat.ofHom (algebraMap K L))) f
      (Spec.map (CommRingCat.ofHom (algebraMap A K)) ≫ l)) :
    Nonempty (EtaleGenerator A L) := by
  have : IsAffine (pullback f l) := isAffine_of_isAffineHom (pullback.snd f l)
  let R := Γ(pullback f l, ⊤)
  obtain ⟨g, hg⟩ := Spec.map_surjective ((pullback f l).isoSpec.inv ≫ pullback.snd f l)
  have hC : IsPullback ((pullback f l).isoSpec.inv ≫ pullback.fst f l) (Spec.map g) f l :=
    .of_iso_pullback ⟨by rw [hg, Category.assoc, Category.assoc, pullback.condition]⟩
      (pullback f l).isoSpec.symm rfl hg.symm
  let j : Spec (.of L) ⟶ Spec R :=
    hC.lift u (Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap A K))) (by rw [h.w, Category.assoc])
  have hj : j ≫ Spec.map g = Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap A K)) := hC.lift_snd _ _ _
  have hsq : IsPullback j (Spec.map (CommRingCat.ofHom (algebraMap K L))) (Spec.map g)
      (Spec.map (CommRingCat.ofHom (algebraMap A K))) :=
    .of_right (by rw [hC.lift_fst]; exact h) hj hC
  obtain ⟨c, hc⟩ := Spec.map_surjective j
  rw [← hc] at hsq
  have hfin : IsFinite (Spec.map g) := MorphismProperty.of_isPullback hC ‹IsFinite f›
  have het : Etale (Spec.map g) := MorphismProperty.of_isPullback hC ‹Etale f›
  rw [IsFinite.SpecMap_iff] at hfin
  rw [HasRingHomProperty.Spec_iff (P := @Etale)] at het
  let : Algebra A R := g.hom.toAlgebra
  let : Algebra R L := c.hom.toAlgebra
  let : Algebra A L := ((algebraMap K L).comp (algebraMap A K)).toAlgebra
  have : IsScalarTower A K L := .of_algebraMap_eq fun _ ↦ rfl
  have hw : g ≫ c = CommRingCat.ofHom (algebraMap A K) ≫ CommRingCat.ofHom (algebraMap K L) :=
    Spec.map_injective (by rw [Spec.map_comp, Spec.map_comp, hsq.w])
  have : IsScalarTower A R L :=
    .of_algebraMap_eq fun x ↦ (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hw) x).symm
  have : Module.Finite A R := hfin
  have : Algebra.Etale A R := het
  have : Algebra.IsPushout A K R L := by
    rw [← CommRingCat.isPushout_iff_isPushout]
    exact (IsPullback.of_map Scheme.Spec (congrArg Quiver.Hom.op hw) hsq).unop
  exact exists_etaleGenerator_of_isPushout A (C := R)

/-- **The valuative criterion.** A morphism from `Spec K` to a proper `𝒳 → Spec R` extends to a
valuation ring `A` of `K` over `R`. -/
theorem exists_extends_of_isProper {K : Type} [Field K] (A : ValuationSubring K) {R : Type}
    [CommRing R] (φ : R →+* A) {𝒳 : Scheme.{0}} (π : 𝒳 ⟶ Spec (.of R)) [IsProper π]
    (η : Spec (.of K) ⟶ 𝒳)
    (h : η ≫ π = Spec.map (CommRingCat.ofHom ((algebraMap A K).comp φ))) :
    ∃ l : Spec (.of A) ⟶ 𝒳, Spec.map (CommRingCat.ofHom (algebraMap A K)) ≫ l = η := by
  have hex : ValuativeCriterion.Existence π :=
    (UniversallyClosed.eq_valuativeCriterion ▸ (inferInstance : UniversallyClosed π)).1
  obtain ⟨⟨l, hl, -⟩⟩ := (hex
    { R := A
      K := K
      i₁ := η
      i₂ := Spec.map (CommRingCat.ofHom φ)
      commSq := ⟨by rw [h, ← Spec.map_comp]; rfl⟩ }).exists_lift
  exact ⟨l, hl⟩

/-! ### The cover -/

open LocalCover SplitLocal SmoothProjCurve CpExt in
/-- **`Y_n → X` is the base change of a finite étale `𝒴_n → 𝒳` over `𝒪_K`** (`splitlocal.tex`
l.23–28): the square of `SplitLocal.exists_finiteEtaleCover` and its generic fibre, with the
morphism `X_K → 𝒳` of the good model `𝒳`. -/
theorem exists_cover_isPullback (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [Algebra ℚ_[p] k]
    [FiniteDimensional ℚ_[p] k] [Algebra k ℂ_[p]] [IsScalarTower ℚ_[p] k ℂ_[p]]
    (K : IntermediateField k ℂ_[p]) [FiniteDimensional k K]
    {X : SmoothProjCurve K} (𝒥 : X.AbelJacobiSystem) (z : X.Point K)
    (𝒢 : GoodModels 𝒥 z (placeSubring p (algebraMap K ℂ_[p]))) {n : ℕ}
    (qY : YQuotient 𝒥 z 𝒢 ℂ_[p] (comap_padicComplexInt p) p n) :
    ∃ (𝒴 : Scheme.{0}) (f : 𝒴 ⟶ 𝒢.curve.sch.left) (v : qY.curve.toOver.left ⟶ 𝒴)
      (x : (X.baseChange K).left ⟶ 𝒢.curve.sch.left), IsFinite f ∧ Etale f ∧
      IsPullback v qY.toCurve.left f x ∧ x ≫ 𝒢.curve.sch.hom = (X.baseChange K).hom ≫
        Spec.map (CommRingCat.ofHom (algebraMap (placeSubring p (algebraMap K ℂ_[p])) K)) := by
  have : IsScalarTower ℚ_[p] K ℂ_[p] := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : FiniteDimensional ℚ_[p] K := Module.Finite.trans k K
  obtain ⟨𝒴, f, q, eY, hf, hfe, -, -, -, hqf, hqY⟩ := exists_finiteEtaleCover p 𝒥 z 𝒢 qY
  have ha : (genericFibre _).map f ≫ 𝒢.curveGeneric.hom = eY.hom ≫ qY.toCurve := by
    rw [← Iso.inv_comp_eq]
    apply qY.hom_ext
    rw [qY.π_toCurve, ← hqY]
    simp only [Category.assoc]
    rw [Iso.hom_inv_id_assoc, ← Functor.map_comp_assoc, hqf, ← 𝒢.torsorGenericIso_hom_toCurve,
      Iso.inv_hom_id_assoc]
  let ι := Spec.map (CommRingCat.ofHom (algebraMap (placeSubring p (algebraMap K ℂ_[p])) K))
  -- the generic fibre of `f`
  have hsq : IsPullback (pullback.fst 𝒴.hom ι) ((genericFibre _).map f).left f.left
      (pullback.fst 𝒢.curve.sch.hom ι) := by
    refine IsPullback.of_bot (v₂₁ := pullback.snd 𝒢.curve.sch.hom ι) (v₂₂ := 𝒢.curve.sch.hom)
      (h₃₁ := ι) ?_ ?_ (IsPullback.of_hasPullback 𝒢.curve.sch.hom ι)
    · have h₁ : ((genericFibre _).map f).left ≫ pullback.snd 𝒢.curve.sch.hom ι =
          pullback.snd 𝒴.hom ι := Over.w ((genericFibre _).map f)
      rw [h₁, Over.w f]
      exact IsPullback.of_hasPullback 𝒴.hom ι
    · exact (pullback.lift_fst _ _ _).symm
  refine ⟨𝒴.left, f.left, eY.inv.left ≫ pullback.fst 𝒴.hom ι,
    𝒢.curveGeneric.inv.left ≫ pullback.fst 𝒢.curve.sch.hom ι, hf, hfe, ?_, ?_⟩
  · refine hsq.of_iso ((Over.forget _).mapIso eY) (Iso.refl _)
      ((Over.forget _).mapIso 𝒢.curveGeneric) (Iso.refl _) ?_ ?_ ?_ ?_
    · have := congr($(eY.hom_inv_id).left)
      rw [Over.comp_left] at this
      simp only [Iso.refl_hom, Category.comp_id, Functor.mapIso_hom, Over.forget_map]
      rw [reassoc_of% this]
      exact (Category.id_comp _).symm
    · exact congr($(ha).left)
    · simp
    · have := congr($(𝒢.curveGeneric.hom_inv_id).left)
      rw [Over.comp_left] at this
      simp only [Iso.refl_hom, Category.comp_id, Functor.mapIso_hom, Over.forget_map]
      rw [reassoc_of% this]
      exact (Category.id_comp _).symm
  · rw [Category.assoc, pullback.condition, ← Category.assoc]
    congr 1
    exact Over.w 𝒢.curveGeneric.inv

end SectionConjecture.SplitPieces.EtaleGeneratorPullback
