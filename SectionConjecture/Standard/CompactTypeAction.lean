import SectionConjecture.Standard.CurveNormalModels
import SectionConjecture.Standard.RelativePicGluing
import SectionConjecture.Standard.CurveAutDescent
import SectionConjecture.Standard.CompactTypeSpecialFibreAut
import SectionConjecture.Foundations.AbelJacobiBaseChange
import SectionConjecture.Foundations.DeckAction
import SectionConjecture.AbelianVarieties.GoodReductionHom
import SectionConjecture.AbelianVarieties.GoodReductionIsogeny
import SectionConjecture.AbelianVarieties.GoodModelBaseChangeExtension
import SectionConjecture.Standard.CompactTypeComponentsBaseChange
import SectionConjecture.AbelianVarieties.GoodModelBaseChangeAV
import TauCeti.AlgebraicGeometry.AbelianVariety.End.BaseChange
import OAI.NumberTheory.Transcendence.Deep.Et.Integral

/-!
# Step 5 of #2313: the action of automorphisms on the special fibre

This file contains the lemmas from which `SmoothProjCurve.NormalModel.action_specialFibre`
(step 5 of #2313, in `Standard/CompactTypeModel.lean`) is proved. The plan was checked by
roed-math on #2313.

Let `O` be a henselian discrete valuation ring of a field `K` of characteristic `0` with
algebraically closed residue field `κ`, `𝒳` a normal model of `X` whose components are the
valuations `v_i` of positive genus, `𝒥` with `P` a representation of its relative `Pic⁰`, and `𝒜`
a good model of the Jacobian `J`. Step 5 says: the endomorphism `A` of `𝒥_κ` induced by an
extension `Ν` of `ν`, with `ν_Ω = Σ_s τ_{s,*}`, acts on the `i`-th factor `Pic⁰(C_i)` by `|M|`.

Proof. The automorphisms `τ_s` of `X_Ω` and a point are defined over one finite extension `L` of
`K` (S1, `exists_common_descent`), and so is the function field (`exists_functionField_descent`).
`O' = W ∩ L` is a henselian DVR with residue field `κ` (S2, `comap_finite_facts`), so
`𝒳' = 𝒳 ⊗_O O'` is a normal model of `X_L` (N7 and `NormalModel.baseChange`, S3). Its components
are the restrictions of the `w_j` (S4, `components_baseChange`), the `τ_{s,L}` permute them
(S5, `isComponentValuation_comap_aut`), so they extend to automorphisms `T_s` of `𝒳'` (N5a). The
special fibre `α_s` of `T_s⁻¹` fixes the `i`-th normalization (S6, `exists_specialFibre_aut`);
let `a_s` classify the normalized pullback of `P₀` along `α_s` (S7, `exists_classifying`).

The comparisons `θ : 𝒜 ≅ 𝒥` and `e : 𝒥 ×_O κ ≅ 𝒥_κ` are chosen once, compatibly with `P` and
`P₀` (S8 and S10, `exists_comparisons`). With them, the special fibre of the extension of
`τ_{s,L,*}` to `𝒜 ⊗ O'` is `a_s` (`specialEnd`). Taking special fibres commutes with base change
(`specialEnd_baseChange`) and with sums (`specialEnd_sum`), and `ν_L = Σ_s τ_{s,L,*}`
(`baseChange_eq_sum_autAction`). So `A = Σ_s a_s`, and `a_s` is the identity on the `i`-th factor
by #2231. For infinitely many automorphisms both sides are `0` (`action_of_infinite`).

The separatedness argument of the plan (S9) is `GoodModel.IsExtension.unique` here, which is
proved: extensions to good models over a DVR are unique.

S5 and S8 are stated in `Standard/CompactTypeModel.lean`, because their arguments use lemmas of that
file (step 1, and the properness of `𝒥` with its good model). The other steps are in this file.

**Why the goal divides here.** Each goal is a separate argument: descent of automorphisms (S1),
commutative algebra of `O'` (S2) and of the components (S4), the step-1 lemma (S5), the geometry of
the special fibre (S6), and the comparison of the Albanese variety with the
Picard scheme under all base changes (S8, S10). The main difficulty is S8; then S4 and S6.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing TauCeti
  TauCeti.AlgebraicGeometry
open OAI.NumberTheory.Transcendence OAI.AlgebraicGeometry.FunctionFieldBSD
open scoped MonObj CategoryTheory.Obj
open SectionConjecture.SmoothProjCurve.GoodModel (comapRingHom genericFibreBaseChangeIso
  pullback_obj_congr)

namespace SectionConjecture.SmoothProjCurve

variable {K : Type} [Field K] {O : ValuationSubring K} {X : SmoothProjCurve K}
  {F : Type} [Field F] [Algebra K F]

/-! ### Base change of the model and its special fibre -/

/-- (S3 of step 5.) **The base change of a normal model** `𝒳 ⊗_O O'`, for a valuation subring
`O'` of an extension `L` of `K` over `O`, when it is integral and normal (N7,
`NormalModel.isIntegral_stalkwiseNormal_baseChange`). It is a normal model of `X_L`: flatness,
projectivity and properness are stable under base change, and its generic fibre is `X_L` by the
pasting of pullbacks. -/
def NormalModel.baseChange (𝒳 : X.NormalModel O) {L : Type} [Field L] [Algebra K L]
    {O' : ValuationSubring L} (hO' : O'.comap (algebraMap K L) = O)
    (h7 : IsIntegral (pullback 𝒳.sch.hom
        (Spec.map (CommRingCat.ofHom (FundamentalInequality.toMap hO')))) ∧
      OAI.NumericalDimensionOne.StalkwiseNormal (pullback 𝒳.sch.hom
        (Spec.map (CommRingCat.ofHom (FundamentalInequality.toMap hO'))))) :
    (X.baseChangeCurve L).NormalModel O' where
  sch := (Over.pullback (Spec.map (CommRingCat.ofHom (comapRingHom (algebraMap K L) hO')))).obj
    𝒳.sch
  flat := inferInstanceAs (Flat (pullback.snd 𝒳.sch.hom
    (Spec.map (CommRingCat.ofHom (comapRingHom (algebraMap K L) hO')))))
  projective := inferInstanceAs (IsProjective (pullback.snd 𝒳.sch.hom
    (Spec.map (CommRingCat.ofHom (comapRingHom (algebraMap K L) hO')))))
  proper := inferInstanceAs (IsProper (pullback.snd 𝒳.sch.hom
    (Spec.map (CommRingCat.ofHom (comapRingHom (algebraMap K L) hO')))))
  integral := h7.1
  normal := h7.2
  generic := genericFibreBaseChangeIso (algebraMap K L) hO' 𝒳.sch ≪≫
    (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K L)))).mapIso 𝒳.generic

/-- **The special fibre of `𝒳` is the fibre of `𝒳 ⊗_O O'`** over the point `ρ' : O' → κ`: the
map `𝒳 ×_O κ → 𝒳 ×_O O'` given by `Spec ρ'`. -/
def NormalModel.specialFibreToBaseChange (𝒳 : X.NormalModel O) {L : Type} [Field L]
    [Algebra K L] {O' : ValuationSubring L} (hO' : O'.comap (algebraMap K L) = O)
    (ρ' : O' →+* ResidueField O)
    (hρ' : ρ'.comp (comapRingHom (algebraMap K L) hO') = residue O) :
    pullback 𝒳.sch.hom (Spec.map (CommRingCat.ofHom (residue O))) ⟶
      pullback 𝒳.sch.hom (Spec.map (CommRingCat.ofHom (comapRingHom (algebraMap K L) hO'))) :=
  pullback.map _ _ _ _ (𝟙 _) (Spec.map (CommRingCat.ofHom ρ')) (𝟙 _) (by simp) (by
    rw [Category.comp_id, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hρ'])

/-- `A ×_K L` is the base change `A_L` of an abelian variety, as group schemes (as in
`PartI/SplitField/Models.lean`). -/
abbrev goodModelBaseChangeAVIso (A : SAV.AbVar K) (L : Type) [Field L] [Algebra K L] :
    (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K L)))).obj A.sch ≅
      (A.baseChange L).sch :=
  Iso.refl _

instance (A : SAV.AbVar K) (L : Type) [Field L] [Algebra K L] :
    IsMonHom (goodModelBaseChangeAVIso A L).hom :=
  inferInstanceAs (IsMonHom (𝟙 _))

/-- `𝒜 ⊗_O O'`, the base change of a good model `𝒜` of `J` to a valuation subring `O'` of `L` over
`O`, as a good model of `J_L` (`SAVGoodModel.baseChange`). -/
abbrev goodModelBaseChange (𝒥X : X.AbelJacobiSystem) (𝒜 : (ofTC 𝒥X.J).GoodModel O) {L : Type}
    [Field L] [Algebra K L] {O' : ValuationSubring L} (hO' : O'.comap (algebraMap K L) = O) :
    (ofTC (𝒥X.J.baseChange L)).GoodModel O' :=
  SAVGoodModel.baseChange 𝒜 (algebraMap K L) hO' ((ofTC 𝒥X.J).baseChange L)
    (goodModelBaseChangeAVIso (ofTC 𝒥X.J) L)

/-- The fibre of `𝒜 ⊗_O O'` along `ρ' : O' → κ` is the special fibre `𝒜 ×_O κ`, by the pasting of
pullbacks, as `ρ'` lies over the residue map of `O`. -/
def goodModelBaseChangeFibreIso (𝒥X : X.AbelJacobiSystem) (𝒜 : (ofTC 𝒥X.J).GoodModel O)
    {L : Type} [Field L] [Algebra K L] {O' : ValuationSubring L}
    (hO' : O'.comap (algebraMap K L) = O) (ρ' : O' →+* ResidueField O)
    (hρ' : ρ'.comp (comapRingHom (algebraMap K L) hO') = residue O) :
    (Over.pullback (Spec.map (CommRingCat.ofHom ρ'))).obj (goodModelBaseChange 𝒥X 𝒜 hO').sch ≅
      (Over.pullback (Spec.map (CommRingCat.ofHom (residue O)))).obj 𝒜.sch :=
  have h : Spec.map (CommRingCat.ofHom ρ') ≫
      Spec.map (CommRingCat.ofHom (comapRingHom (algebraMap K L) hO')) =
        Spec.map (CommRingCat.ofHom (residue O)) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hρ']
  ((Over.pullbackComp (Spec.map (CommRingCat.ofHom ρ'))
    (Spec.map (CommRingCat.ofHom (comapRingHom (algebraMap K L) hO')))).app 𝒜.sch).symm ≪≫
      eqToIso (pullback_obj_congr h 𝒜.sch)

/-- **The special fibre of an endomorphism of `J_L`.** Let `𝒜` be a good model of `J` over `O`,
`θ : 𝒜 ≅ 𝒥` and `e : 𝒥 ×_O κ ≅ 𝒥_κ`. For a DVR `O' ⊆ L` over `O` and `ρ' : O' → κ` over the
residue map of `O`, an endomorphism `f` of `J_L` extends uniquely to the good model `𝒜 ⊗_O O'`
(`GoodModel.existsUnique_isExtension`). Its fibre along `ρ'`, which is `𝒜 ×_O κ` by the pasting of
pullbacks, is an endomorphism of `𝒥_κ` through `θ` and `e`. -/
def specialEnd (𝒥X : X.AbelJacobiSystem) {𝒥 : AGp (Spec (.of O))}
    (𝒜 : (ofTC 𝒥X.J).GoodModel O) (θ : 𝒜.sch ≅ 𝒥.over)
    (e : (Over.pullback (Spec.map (CommRingCat.ofHom (residue O)))).obj 𝒥.over ≅
      (𝒥.baseChange (Spec.map (CommRingCat.ofHom (residue O)))).over)
    {L : Type} [Field L] [Algebra K L] {O' : ValuationSubring L}
    (hO' : O'.comap (algebraMap K L) = O) [IsDiscreteValuationRing O']
    (ρ' : O' →+* ResidueField O)
    (hρ' : ρ'.comp (comapRingHom (algebraMap K L) hO') = residue O)
    (f : 𝒥X.J.baseChange L ⟶ 𝒥X.J.baseChange L) :
    (𝒥.baseChange (Spec.map (CommRingCat.ofHom (residue O)))).over ⟶
      (𝒥.baseChange (Spec.map (CommRingCat.ofHom (residue O)))).over :=
  e.inv ≫ (Over.pullback (Spec.map (CommRingCat.ofHom (residue O)))).map θ.inv ≫
    (goodModelBaseChangeFibreIso 𝒥X 𝒜 hO' ρ' hρ').inv ≫
      (Over.pullback (Spec.map (CommRingCat.ofHom ρ'))).map
        (Classical.choose ((goodModelBaseChange 𝒥X 𝒜 hO').existsUnique_isExtension
          (goodModelBaseChange 𝒥X 𝒜 hO') f).exists) ≫
      (goodModelBaseChangeFibreIso 𝒥X 𝒜 hO' ρ' hρ').hom ≫
        (Over.pullback (Spec.map (CommRingCat.ofHom (residue O)))).map θ.hom ≫ e.hom

/-! ### Descent to a finite extension -/

/-- Enlarge a field of definition inside `Ω` by pulling back both maps of the isomorphism. -/
private theorem exists_aut_of_le {Ω : Type} [Field Ω] [Algebra K Ω]
    {E L : IntermediateField K Ω} (hle : E ≤ L)
    (τ : Aut (X.baseChange Ω)) (σ : Aut (X.baseChange E))
    (h : τ.hom.left ≫ baseChangeProj X.toOver E.val =
      baseChangeProj X.toOver E.val ≫ σ.hom.left) :
    ∃ τL : Aut (X.baseChange L), τ.hom.left ≫ baseChangeProj X.toOver L.val =
      baseChangeProj X.toOver L.val ≫ τL.hom.left := by
  let i := IntermediateField.inclusion hle
  let p := baseChangeProj X.toOver i
  have hp : IsPullback p (X.baseChange L).hom (X.baseChange E).hom
      (Spec.map (CommRingCat.ofHom i.toRingHom)) := isPullback_baseChangeProj X.toOver i
  have lift (a : X.baseChange E ⟶ X.baseChange E) :
      ∃ b : X.baseChange L ⟶ X.baseChange L, b.left ≫ p = p ≫ a.left := by
    have hw : (p ≫ a.left) ≫ (X.baseChange E).hom =
        (X.baseChange L).hom ≫ Spec.map (CommRingCat.ofHom i.toRingHom) := by
      rw [Category.assoc, a.w, hp.w]
    exact ⟨Over.homMk (hp.lift _ _ hw) (hp.lift_snd _ _ hw), hp.lift_fst _ _ hw⟩
  obtain ⟨b, hb⟩ := lift σ.hom
  obtain ⟨c, hc⟩ := lift σ.inv
  have inverse {u v : X.baseChange L ⟶ X.baseChange L}
      {a d : X.baseChange E ⟶ X.baseChange E} (hu : u.left ≫ p = p ≫ a.left)
      (hv : v.left ≫ p = p ≫ d.left) (had : a ≫ d = 𝟙 _) : u ≫ v = 𝟙 _ := by
    refine Over.OverMorphism.ext (hp.hom_ext ?_ (by rw [Over.w, Over.w]))
    rw [Over.comp_left, Category.assoc, hv, ← Category.assoc, hu, Category.assoc,
      ← Over.comp_left, had, Over.id_left, Over.id_left, Category.id_comp, Category.comp_id]
  refine ⟨⟨b, c, inverse hb hc σ.hom_inv_id, inverse hc hb σ.inv_hom_id⟩, ?_⟩
  have hcomp : baseChangeProj X.toOver L.val ≫ p = baseChangeProj X.toOver E.val := by
    refine bc_ext ?_ ?_
    · simp only [p, Category.assoc, baseChangeProj_bcFst]
    · rw [Category.assoc, hp.w, baseChangeProj_hom_assoc, baseChangeProj_hom,
        ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      rfl
  change τ.hom.left ≫ _ = _ ≫ b.left
  refine hp.hom_ext ?_ ?_
  · rw [Category.assoc, hcomp, h, Category.assoc, hb, ← Category.assoc, hcomp]
  · rw [Category.assoc, Category.assoc, b.w, baseChangeProj_hom, ← Category.assoc, τ.hom.w]

/-- (S1 of step 5.) **A common field of definition.** Let `X` have genus at least `2` over a field
`K` of characteristic `0` and `Ω ⊇ K` be algebraically closed. Finitely many automorphisms `τ_s` of
`X_Ω` are base changes of automorphisms `τ_{s,L}` of `X_L` for one finite extension `L ⊆ Ω` of
`K`, which can be chosen with an `L`-point of `X`.

Each `τ_s` descends to a finite extension (`exists_aut_descent`, N5b); the compositum of these and
of the field of definition of a point of `X` with values in the algebraic closure of `K` in `Ω` is
finite, and the descended automorphisms base change to it. -/
theorem exists_common_descent [CharZero K] (hF : IsCurveFunctionField K F)
    (ηX : SAV.spec K F ⟶ X.toOver) (hη : Flat ηX.left ∧ Mono ηX.left)
    (hg : 2 ≤ TauCeti.genus K F) {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra K Ω]
    {M : Type} [Finite M] (τ : M → Aut (X.baseChange Ω)) :
    ∃ (L : IntermediateField K Ω) (_ : FiniteDimensional K L) (_ : X.Point L)
      (τL : M → Aut (X.baseChange L)), ∀ s,
        (τ s).hom.left ≫ baseChangeProj X.toOver L.val =
          baseChangeProj X.toOver L.val ≫ (τL s).hom.left := by
  choose E hE σ hσ using fun s ↦ exists_aut_descent X hF ηX hη hg (τ s)
  obtain ⟨P, _, _, hP, ⟨x⟩⟩ := JacobianExistence.exists_finite_point X
  let j : P →ₐ[K] Ω := IsAlgClosed.lift
  have : FiniteDimensional K j.fieldRange := Module.Finite.equiv j.equivFieldRange.toLinearEquiv
  let L := j.fieldRange ⊔ ⨆ s, E s
  have : FiniteDimensional K L := by
    unfold L
    infer_instance
  let i : P →ₐ[K] L := (IntermediateField.inclusion
    (show j.fieldRange ≤ L from le_sup_left)).comp j.equivFieldRange.toAlgHom
  choose τL hτL using fun s ↦ exists_aut_of_le (X := X) (L := L)
    ((le_iSup E s).trans le_sup_right) (τ s) (σ s) (hσ s)
  exact ⟨L, inferInstance, X.rationalPointOfSpec (SAV.specMap i ≫ x), τL, hτL⟩

/-- A flat field-valued point factors through any presentation of the generic point. -/
private theorem exists_field_map_of_flat {E : Type} [Field E]
    {Y : Scheme.{0}} [IrreducibleSpace Y] (f : Spec (.of F) ⟶ Y) [Flat f]
    (g : Spec (.of E) ⟶ Y) [Flat g] [Mono g] :
    ∃ i : E →+* F, f = Spec.map (CommRingCat.ofHom i) ≫ g := by
  obtain ⟨j, hj⟩ := g.exists_iso_generic_of_flat_mono
  have := f.isDominant_of_flat
  let x := genericPoint (Spec (.of F))
  let q := (Spec (.of F)).fromSpecStalk x
  have : Surjective q := ⟨Function.surjective_to_subsingleton _⟩
  have : IsIso q := Flat.isIso_of_surjective_of_mono _
  have lift (y : Y) (hy : f x = y) :
      ∃ a : Spec (.of F) ⟶ Spec (Y.presheaf.stalk y), a ≫ Y.fromSpecStalk y = f := by
    subst y
    exact ⟨inv q ≫ Spec.map (f.stalkMap x), by
      rw [Category.assoc, Scheme.SpecMap_stalkMap_fromSpecStalk]
      exact IsIso.inv_hom_id_assoc q f⟩
  obtain ⟨a, ha⟩ := lift _ f.apply_genericPoint
  obtain ⟨i, hi⟩ := Spec.map_surjective (a ≫ j.inv)
  refine ⟨i.hom, ?_⟩
  change f = Spec.map i ≫ g
  rw [hi, ← hj, Category.assoc, Iso.inv_hom_id_assoc, ha]

/-- (S1 of step 5, function fields.) **The function field of `X_L` inside `F_Ω`.** Let
`L ⊆ Ω` be a finite extension of `K` and `τ_{s,L}` automorphisms of `X_L` whose base changes are the
`τ_s`. Then the function field `F_L` of `X_L` embeds in `F_Ω`, compatibly with the generic points
and with `F ⊆ F_L`, and `τ_{s,F}` restricts to the automorphism `τ_{s,F_L}` of `F_L` induced by
`τ_{s,L}`.

The flat projections between the curves give field embeddings by factoring through their
generic points. The compatibility with `τ_s` follows by cancellation at the generic point. -/
theorem exists_functionField_descent [CharZero K] (hF : IsCurveFunctionField K F)
    (ηX : SAV.spec K F ⟶ X.toOver) (hη : Flat ηX.left ∧ Mono ηX.left)
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] {FΩ : Type} [Field FΩ] [Algebra Ω FΩ]
    [Algebra F FΩ] [Algebra K FΩ] [IsScalarTower K Ω FΩ] [IsScalarTower K F FΩ]
    (hFΩ : IsCurveFunctionField Ω FΩ)
    (hgen : IntermediateField.adjoin Ω (Set.range (algebraMap F FΩ)) = ⊤)
    (ηΩ : SAV.spec Ω FΩ ⟶ X.baseChange Ω) (hηΩ : Flat ηΩ.left ∧ Mono ηΩ.left)
    (hηΩη : ηΩ.left ≫ pullback.fst _ _ =
      Spec.map (CommRingCat.ofHom (algebraMap F FΩ)) ≫ ηX.left)
    (L : IntermediateField K Ω) [FiniteDimensional K L] {M : Type}
    (τ : M → Aut (X.baseChange Ω)) (τF : M → FΩ ≃ₐ[Ω] FΩ)
    (hτ : ∀ s, ηΩ ≫ (τ s).hom = SAV.specMap (τF s).toAlgHom ≫ ηΩ)
    (τL : M → Aut (X.baseChange L))
    (hτL : ∀ s, (τ s).hom.left ≫ baseChangeProj X.toOver L.val =
      baseChangeProj X.toOver L.val ≫ (τL s).hom.left) :
    ∃ (FL : Type) (_ : Field FL) (_ : Algebra L FL) (_ : Algebra F FL) (_ : Algebra FL FΩ)
      (ηL : SAV.spec L FL ⟶ (X.baseChangeCurve L).toOver) (τFL : M → FL ≃ₐ[L] FL),
      Flat ηL.left ∧ Mono ηL.left ∧ IsCurveFunctionField L FL ∧
      (algebraMap FL FΩ).comp (algebraMap L FL) = (algebraMap Ω FΩ).comp (algebraMap L Ω) ∧
      (algebraMap FL FΩ).comp (algebraMap F FL) = algebraMap F FΩ ∧
      ηL.left ≫ pullback.fst _ _ = Spec.map (CommRingCat.ofHom (algebraMap F FL)) ≫ ηX.left ∧
      ηΩ.left ≫ baseChangeProj X.toOver L.val =
        Spec.map (CommRingCat.ofHom (algebraMap FL FΩ)) ≫ ηL.left ∧
      ∀ s, ηL ≫ (τL s).hom = SAV.specMap (τFL s).toAlgHom ≫ ηL ∧
        ∀ x, algebraMap FL FΩ (τFL s x) = τF s (algebraMap FL FΩ x) := by
  -- The flat generic points suffice, independently of the description by generators.
  clear hF hFΩ hgen
  obtain ⟨FL, _, _, ηL, hFL, hflat, hmono⟩ := (X.baseChangeCurve L).exists_curveFunctionField
  have : IsIntegral X.toOver.left := GeometricallyIntegral.isIntegral_of_subsingleton X.toOver.hom
  have : GeometricallyIntegral (X.baseChangeCurve L).toOver.hom :=
    (X.baseChangeCurve L).geometricallyIntegral
  have : IsIntegral (X.baseChange L).left :=
    GeometricallyIntegral.isIntegral_of_subsingleton (X.baseChangeCurve L).toOver.hom
  have := hη.1
  have := hη.2
  have := hηΩ.1
  have : Flat (baseChangeProj X.toOver L.val) :=
    MorphismProperty.of_isPullback (P := @Flat) (isPullback_baseChangeProj X.toOver L.val).flip
      inferInstance
  obtain ⟨i, hi⟩ := exists_field_map_of_flat (ηL.left ≫ bcFst L X.toOver) ηX.left
  obtain ⟨j, hj⟩ := exists_field_map_of_flat (ηΩ.left ≫ baseChangeProj X.toOver L.val) ηL.left
  choose τFL hτFL using fun s ↦ Standard.exists_field_aut_of_model_iso
    (X.baseChangeCurve L) ηL ⟨hflat, hmono⟩ (τL s)
  refine ⟨FL, inferInstance, inferInstance, i.toAlgebra, j.toAlgebra, ηL, τFL, hflat, hmono,
    hFL, ?_, ?_, hi, hj, fun s ↦ ⟨hτFL s, fun x ↦ ?_⟩⟩
  · have h := congrArg (· ≫ (X.baseChange L).hom) hj
    rw [Category.assoc, baseChangeProj_hom, ← Category.assoc, ηΩ.w, Category.assoc, ηL.w] at h
    change Spec.map (CommRingCat.ofHom (algebraMap Ω FΩ)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap L Ω)) =
      Spec.map (CommRingCat.ofHom j) ≫ Spec.map (CommRingCat.ofHom (algebraMap L FL)) at h
    rw [← Spec.map_comp, ← Spec.map_comp] at h
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective h.symm)
  · have h := congrArg (· ≫ bcFst L X.toOver) hj
    rw [Category.assoc, baseChangeProj_bcFst, Category.assoc, hi, ← Category.assoc,
      ← Spec.map_comp] at h
    exact congrArg CommRingCat.Hom.hom
      (Spec.map_injective ((cancel_mono ηX.left).mp (h.symm.trans hηΩη)))
  · have h₁ : ηΩ.left ≫ (τ s).hom.left =
        Spec.map (CommRingCat.ofHom (τF s).toAlgHom.toRingHom) ≫ ηΩ.left := congr($(hτ s).left)
    have h₂ : ηL.left ≫ (τL s).hom.left =
        Spec.map (CommRingCat.ofHom (τFL s).toAlgHom.toRingHom) ≫ ηL.left := congr($(hτFL s).left)
    have h : CommRingCat.ofHom (τFL s).toAlgHom.toRingHom ≫ CommRingCat.ofHom j =
        CommRingCat.ofHom j ≫ CommRingCat.ofHom (τF s).toAlgHom.toRingHom := by
      apply Spec.map_injective
      rw [← cancel_mono ηL.left, Spec.map_comp, Spec.map_comp, Category.assoc, ← h₂,
        ← Category.assoc, ← hj, Category.assoc, ← hτL, ← Category.assoc, h₁,
        Category.assoc, hj, Category.assoc]
    exact ConcreteCategory.congr_hom h x

/-- (S2 of step 5.) **The valuation ring of a finite extension.** Let `O` be a henselian discrete
valuation ring of a field `K` of characteristic `0` with algebraically closed residue field `κ`,
`L/K` finite and `O' ⊆ L` a valuation subring over `O`. Then `O'` is a henselian discrete valuation
ring, and its residue field is `κ`: it is algebraically closed, separable over `κ`, and there is
`ρ' : O' → κ` over the residue map of `O`.

`O'` is a discrete valuation ring by `isDiscreteValuationRing_of_comap_eq`
(`Foundations/GaussValuation.lean`). The integral closure of `O` in `L` is local by henselianity.
By `FundamentalInequality.exists_mul_eq`, each element of `O'` is a quotient of integral elements
with denominator outside this unique maximal ideal. Thus `O'` is integral over `O` and hence
henselian. Its residue field is finite over the algebraically closed `κ` (roed-math on #2313). -/
theorem comap_finite_facts [CharZero K] [IsDiscreteValuationRing O] [HenselianLocalRing O]
    [IsAlgClosed (ResidueField O)] {L : Type} [Field L] [Algebra K L] [FiniteDimensional K L]
    {O' : ValuationSubring L} (hO' : O'.comap (algebraMap K L) = O) :
    IsDiscreteValuationRing O' ∧ HenselianLocalRing O' ∧ IsAlgClosed (ResidueField O') ∧
      (letI := FundamentalInequality.residueAlgebra hO'
       Algebra.IsSeparable (ResidueField O) (ResidueField O')) ∧
      ∃ ρ' : O' →+* ResidueField O, ρ'.comp (comapRingHom (algebraMap K L) hO') = residue O := by
  let := FundamentalInequality.residueAlgebra hO'
  have := FundamentalInequality.finiteDimensional hO'
  let e : ResidueField O ≃+* ResidueField O' := RingEquiv.ofBijective
    (algebraMap _ _) IsAlgClosed.algebraMap_bijective_of_isIntegral
  refine ⟨FundamentalInequality.isDiscreteValuationRing_of_comap_eq hO', ?_,
    IsAlgClosed.of_ringEquiv _ _ e, Algebra.IsAlgebraic.isSeparable_of_perfectField,
    e.symm.toRingHom.comp (residue O'), ?_⟩
  · let : Algebra O L := ((algebraMap K L).comp (algebraMap O K)).toAlgebra
    have : IsScalarTower O K L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    let : Algebra O O' := (FundamentalInequality.toMap hO').toAlgebra
    have : IsScalarTower O O' L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have : IsLocalRing (integralClosure O L) := Hensel.local_of_domain O
    have : Algebra.IsIntegral O O' := by
      refine ⟨fun x ↦ (isIntegral_algebraMap_iff (B := L)).mp ?_⟩
      obtain ⟨s, b, hs, hb, hvs, hxs⟩ := FundamentalInequality.exists_mul_eq hO' x.2
      -- The denominator avoids the unique maximal ideal of the integral closure.
      have hu : IsUnit (⟨s, hs⟩ : integralClosure O L) := by
        apply notMem_maximalIdeal.mp
        rw [← eq_maximalIdeal (FundamentalInequality.isMaximal_closureIdeal hO'),
          FundamentalInequality.mem_closureIdeal, ValuationSubring.mem_nonunits_iff, hvs]
        exact lt_irrefl _
      obtain ⟨t, ht⟩ := hu.exists_right_inv
      have ht' : s * (t : L) = 1 := congrArg Subtype.val ht
      have he : algebraMap O' L x = b * (t : L) := by
        rw [← hxs, mul_assoc, ht', mul_one]
        rfl
      rw [he]
      exact hb.mul t.2
    exact Hensel.henselian_of_integral O
  · ext x
    apply e.injective
    exact (e.apply_symm_apply _).trans
      (FundamentalInequality.residueAlgebra_algebraMap_residue hO' x).symm

/-! ### The components of the base change -/

/-- (S4 of step 5.) **The components of `𝒳 ⊗_O O'`.** Let `𝒳` be a normal model whose components
are exactly the centres of the distinct valuations `v_j` (ramification index `1`, function fields
of positive genus with `Σ_j g(κ(v_j)) = g(F)`), `w_j` valuations of `F_Ω` over `v_j` and over `W`,
`L ⊆ Ω` finite over `K` with `O' = W ∩ L`, and `F_L ⊆ F_Ω` the function field of `X_L`. Then the
components of `𝒳' = 𝒳 ⊗_O O'` are exactly the centres of the distinct valuations
`w_j ∩ F_L`, with ramification index `1` over `O'`, the same residue fields up to the identification
of `κ(O')` with `κ`, and the same genera.

Proof (roed-math on #2313). `L/K` is totally ramified with residue field `κ`, and `O'` is finite
over `O`, so `O' = O[ϖ']` with `ϖ'` a root of an Eisenstein polynomial (J.-P. Serre, *Local
Fields*, Springer 1979, I §6, Proposition 18). `𝒳` is normal and `v_j` is its local ring at the
generic point of a component, so the local ring of `𝒳'` there is `v_j ⊗_O O' = v_j[ϖ']`. As
`ϖ_O` is a uniformizer of `v_j`, the polynomial stays Eisenstein over `v_j`, so `v_j[ϖ']` is a
discrete valuation ring with uniformizer `ϖ'` and residue field `κ(v_j)`. The special fibre of
`𝒳'` is that of `𝒳`, so these are all the components. -/
theorem NormalModel.components_baseChange [CharZero K] [IsDiscreteValuationRing O]
    [HenselianLocalRing O] [IsAlgClosed (ResidueField O)] (𝒳 : X.NormalModel O)
    (ηX : SAV.spec K F ⟶ X.toOver) (hη : Flat ηX.left ∧ Mono ηX.left)
    (hF : IsCurveFunctionField K F) {V : Type} [Fintype V] (v : V → ValuationSubring F)
    (hinj : Function.Injective v) (hv : ∀ i, (v i).comap (algebraMap K F) = O)
    (he : ∀ i, ∀ x : F, x ≠ 0 → ∃ c : K, (v i).valuation x = (v i).valuation (algebraMap K F c))
    (hκ : ∀ i, letI := FundamentalInequality.residueAlgebra (hv i)
      TauCeti.IsFunctionField (ResidueField O) (ResidueField (v i)))
    (hpos : ∀ i, 0 < (letI := FundamentalInequality.residueAlgebra (hv i)
      TauCeti.genus (ResidueField O) (ResidueField (v i))))
    (hsum : ∑ i, (letI := FundamentalInequality.residueAlgebra (hv i)
      TauCeti.genus (ResidueField O) (ResidueField (v i))) = TauCeti.genus K F)
    (hcomp : ∀ i, ∃ ζ, 𝒳.IsComponentValuation ηX (v i) ζ)
    (hall : ∀ ζ, 𝒳.IsComponentPoint ζ → ∃ i, 𝒳.IsComponentValuation ηX (v i) ζ)
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] (W : ValuationSubring Ω)
    {FΩ : Type} [Field FΩ] [Algebra Ω FΩ] [Algebra F FΩ] (w : V → ValuationSubring FΩ)
    (hwv : ∀ i, (w i).comap (algebraMap F FΩ) = v i)
    (hwW : ∀ i, (w i).comap (algebraMap Ω FΩ) = W)
    (L : IntermediateField K Ω) [FiniteDimensional K L]
    (hO' : (W.comap (algebraMap L Ω)).comap (algebraMap K L) = O)
    [IsDiscreteValuationRing (W.comap (algebraMap L Ω))]
    (h7 : IsIntegral (pullback 𝒳.sch.hom
        (Spec.map (CommRingCat.ofHom (FundamentalInequality.toMap hO')))) ∧
      OAI.NumericalDimensionOne.StalkwiseNormal (pullback 𝒳.sch.hom
        (Spec.map (CommRingCat.ofHom (FundamentalInequality.toMap hO')))))
    {FL : Type} [Field FL] [Algebra L FL] [Algebra F FL] [Algebra FL FΩ]
    (ηL : SAV.spec L FL ⟶ (X.baseChangeCurve L).toOver) (hηL : Flat ηL.left ∧ Mono ηL.left)
    (hFL : IsCurveFunctionField L FL)
    (hLFL : (algebraMap FL FΩ).comp (algebraMap L FL) = (algebraMap Ω FΩ).comp (algebraMap L Ω))
    (hFFL : (algebraMap FL FΩ).comp (algebraMap F FL) = algebraMap F FΩ)
    (hηLX : ηL.left ≫ pullback.fst _ _ = Spec.map (CommRingCat.ofHom (algebraMap F FL)) ≫ ηX.left) :
    ∃ hv' : ∀ i, ((w i).comap (algebraMap FL FΩ)).comap (algebraMap L FL) =
        W.comap (algebraMap L Ω),
      Function.Injective (fun i => (w i).comap (algebraMap FL FΩ)) ∧
      (∀ i, ∀ x : FL, x ≠ 0 → ∃ c : L, ((w i).comap (algebraMap FL FΩ)).valuation x =
        ((w i).comap (algebraMap FL FΩ)).valuation (algebraMap L FL c)) ∧
      (∀ i, letI := FundamentalInequality.residueAlgebra (hv' i)
        TauCeti.IsFunctionField (ResidueField (W.comap (algebraMap L Ω)))
          (ResidueField ((w i).comap (algebraMap FL FΩ)))) ∧
      (∀ i, 0 < (letI := FundamentalInequality.residueAlgebra (hv' i)
        TauCeti.genus (ResidueField (W.comap (algebraMap L Ω)))
          (ResidueField ((w i).comap (algebraMap FL FΩ))))) ∧
      (∑ i, (letI := FundamentalInequality.residueAlgebra (hv' i)
        TauCeti.genus (ResidueField (W.comap (algebraMap L Ω)))
          (ResidueField ((w i).comap (algebraMap FL FΩ)))) = TauCeti.genus L FL) ∧
      (∀ i, ∃ ζ, (𝒳.baseChange hO' h7).IsComponentValuation ηL
        ((w i).comap (algebraMap FL FΩ)) ζ) ∧
      ∀ ζ, (𝒳.baseChange hO' h7).IsComponentPoint ζ → ∃ i,
        (𝒳.baseChange hO' h7).IsComponentValuation ηL ((w i).comap (algebraMap FL FΩ)) ζ := by
  have hcomm := algebraMap_comp_eq_of_genericPoint hηLX
  have hv' (i : V) : ((w i).comap (algebraMap FL FΩ)).comap (algebraMap L FL) =
      W.comap (algebraMap L Ω) := by
    rw [ValuationSubring.comap_comap, hLFL, ← ValuationSubring.comap_comap, hwW]
  have hw (i : V) : ((w i).comap (algebraMap FL FΩ)).comap (algebraMap F FL) = v i := by
    rw [ValuationSubring.comap_comap, hFFL, hwv]
  refine ⟨hv', ?_⟩
  -- the projection `𝒳 ⊗_O O' → 𝒳`, which is flat
  let q := Spec.map (CommRingCat.ofHom (comapRingHom (algebraMap K L) hO'))
  have hq : Flat q := flat_specMap_comapRingHom hO'
  let p : (𝒳.baseChange hO' h7).sch.left ⟶ 𝒳.sch.left := pullback.fst 𝒳.sch.hom q
  have hpf : Flat p := inferInstanceAs (Flat (pullback.fst 𝒳.sch.hom q))
  have hp : p ≫ 𝒳.sch.hom = (𝒳.baseChange hO' h7).sch.hom ≫ q := pullback.condition
  have hgen : (𝒳.baseChange hO' h7).genericPoint ηL ≫ p =
      Spec.map (CommRingCat.ofHom (algebraMap F FL)) ≫ 𝒳.genericPoint ηX := by
    have h1 := genericFibre_baseChange_inv_fst (algebraMap K L) hO' 𝒳.sch 𝒳.generic
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (ηL.left ≫ ·) ((Category.assoc _ _ _).trans h1)).trans ?_
    exact (reassoc_of% hηLX) _
  refine components_of_flat hO' hηL hF hFL hcomm
    (adjoin_range_eq_top_of_genericPoint hηL.2 hηLX) p hp hgen (fun ζ hζ ↦ ?_) hinj hv he hpos
    hsum hcomp hall hw hv'
  obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := 𝒳.sch.hom) (g := q) ζ
    (closedPoint _) (hζ.1.trans ((specMap_comapRingHom_eq_closedPoint_iff hO' _).mpr rfl).symm)
  exact ⟨z, hz⟩

/-! ### The special fibre of the extended automorphisms -/

/-- (S6 of step 5.) **The extended automorphisms fix the `i`-th normalization.** Let `𝒳` be a
normal model whose components are exactly the centres of the `v_j`, with normalizations
`ν_j : C_j → 𝒳_κ` of the components, `ν_i` over the component of `v_i`. Let `L`, `O'`, `ρ'` be as in
S2, `𝒳' = 𝒳 ⊗_O O'`, `τ_L` an automorphism of `X_L` acting on `F_L` by `τ_{F_L}`, and `T` an
automorphism of `𝒳'` extending `τ_L`. If `τ_{F_L}` fixes the valuation `u = w_i ∩ F_L` over `v_i`
and acts trivially on its residue field (stated for `w_i` and the action `σ` on `F_Ω` that restricts
to `τ_{F_L}`), then the special fibre `α` of `T⁻¹`, an automorphism of
`𝒳_κ` (the fibre of `𝒳'` along `ρ'`), satisfies `ν_i ≫ α = ν_i`.

`u` lies over `O'`, which is the only valuation ring of `L` over the henselian `O`, and over `v_i`,
so it is the local ring `v_i ⊗_O O'` of `𝒳'` at the `i`-th component (a DVR as in S4, as `e = 1`).
`T` maps the component of `u` to itself and is the identity on its function field
`κ(u) = κ(v_i)`. So `ν_i ≫ α` and `ν_i` agree on a dense open of the reduced curve `C_i`, hence
agree, `𝒳_κ` being separated (roed-math on #2313). -/
theorem NormalModel.exists_specialFibre_aut [CharZero K] [IsDiscreteValuationRing O]
    [HenselianLocalRing O] [IsAlgClosed (ResidueField O)] (𝒳 : X.NormalModel O)
    (ηX : SAV.spec K F ⟶ X.toOver) (hη : Flat ηX.left ∧ Mono ηX.left) {V : Type} [Fintype V]
    (v : V → ValuationSubring F)
    (he : ∀ i, ∀ x : F, x ≠ 0 → ∃ c : K, (v i).valuation x = (v i).valuation (algebraMap K F c))
    (hcomp : ∀ i, ∃ ζ, 𝒳.IsComponentValuation ηX (v i) ζ)
    (hall : ∀ ζ, 𝒳.IsComponentPoint ζ → ∃ i, 𝒳.IsComponentValuation ηX (v i) ζ)
    {C : V → SmoothProjCurve (ResidueField O)}
    (ν : ∀ i, (C i).toSFT ⟶ RelPic.specialFibre 𝒳.toSFT) (hν : ReducedCurve.IsNormalization ν)
    (hνv : ∀ i, ∃ ζ, 𝒳.IsComponentValuation ηX (v i) ζ ∧
      ∃ y, ((ν i).hom ≫ pullback.fst _ _).base y = ζ)
    {L : Type} [Field L] [Algebra K L] [FiniteDimensional K L] {O' : ValuationSubring L}
    (hO' : O'.comap (algebraMap K L) = O) [IsDiscreteValuationRing O']
    (h7 : IsIntegral (pullback 𝒳.sch.hom
        (Spec.map (CommRingCat.ofHom (FundamentalInequality.toMap hO')))) ∧
      OAI.NumericalDimensionOne.StalkwiseNormal (pullback 𝒳.sch.hom
        (Spec.map (CommRingCat.ofHom (FundamentalInequality.toMap hO')))))
    (ρ' : O' →+* ResidueField O)
    (hρ' : ρ'.comp (comapRingHom (algebraMap K L) hO') = residue O)
    {FL : Type} [Field FL] [Algebra L FL] [Algebra F FL]
    (ηL : SAV.spec L FL ⟶ (X.baseChangeCurve L).toOver) (hηL : Flat ηL.left ∧ Mono ηL.left)
    (hηLX : ηL.left ≫ pullback.fst _ _ = Spec.map (CommRingCat.ofHom (algebraMap F FL)) ≫ ηX.left)
    (τL : Aut (X.baseChange L)) (τFL : FL ≃ₐ[L] FL)
    (hτL : ηL ≫ τL.hom = SAV.specMap τFL.toAlgHom ≫ ηL) (T : Aut (𝒳.baseChange hO' h7).sch)
    (hT : (genericFibre O').map T.hom ≫ (𝒳.baseChange hO' h7).generic.hom =
      (𝒳.baseChange hO' h7).generic.hom ≫ τL.hom)
    {FΩ : Type} [Field FΩ] [Algebra F FΩ] [Algebra FL FΩ]
    (hFFL : (algebraMap FL FΩ).comp (algebraMap F FL) = algebraMap F FΩ) (σ : FΩ →+* FΩ)
    (hσ : ∀ x, algebraMap FL FΩ (τFL x) = σ (algebraMap FL FΩ x)) (i : V)
    (wi : ValuationSubring FΩ) (hwi : wi.comap (algebraMap F FΩ) = v i)
    (hfix : wi.comap σ = wi) (htriv : ∀ x ∈ wi, wi.valuation (σ x - x) < 1) :
    ∃ α : RelPic.specialFibre 𝒳.toSFT ⟶ RelPic.specialFibre 𝒳.toSFT, IsIso α ∧ ν i ≫ α = ν i ∧
      α.hom ≫ 𝒳.specialFibreToBaseChange hO' ρ' hρ' =
        𝒳.specialFibreToBaseChange hO' ρ' hρ' ≫ T.inv.left := by
  obtain ⟨ζ, hζ, hy⟩ := hνv i
  have hp : IsPullback
      (pullback.fst 𝒳.sch.hom (Spec.map (CommRingCat.ofHom (comapRingHom (algebraMap K L) hO'))))
      (𝒳.baseChange hO' h7).sch.hom 𝒳.sch.hom
      (Spec.map (CommRingCat.ofHom (FundamentalInequality.toMap hO'))) :=
    IsPullback.of_hasPullback _ _
  -- the generic point of `𝒳 ⊗_O O'` lies over that of `𝒳`
  have hgen : (𝒳.baseChange hO' h7).genericPoint ηL ≫
      pullback.fst 𝒳.sch.hom (Spec.map (CommRingCat.ofHom (comapRingHom (algebraMap K L) hO'))) =
        Spec.map (CommRingCat.ofHom (algebraMap F FL)) ≫ 𝒳.genericPoint ηX := by
    have h1 := genericFibreBaseChangeIso_inv_fst (algebraMap K L) hO' 𝒳.sch 𝒳.generic
    have h2 := congrArg (ηL.left ≫ ·) h1
    refine (Category.assoc _ _ _).trans ((congrArg (ηL.left ≫ ·) (Category.assoc _ _ _)).trans
      (h2.trans ?_))
    exact (reassoc_of% hηLX) _
  refine NormalModel.exists_fibre_aut 𝒳 (𝒳.baseChange hO' h7) ηX hη ηL hηL hp hgen ρ' hρ'
    (j := 𝒳.specialFibreToBaseChange hO' ρ' hρ') ?_ ?_ τFL T
    ((𝒳.baseChange hO' h7).genericPoint_comp_aut ηL τL τFL hτL T hT) hζ (ν i) hy
    (u := wi.comap (algebraMap FL FΩ)) ?_ (fun x => ?_) (fun x hx => ?_)
  · exact (pullback.lift_fst _ _ _).trans (Category.comp_id _)
  · exact pullback.lift_snd _ _ _
  · rw [ValuationSubring.comap_comap, hFFL, hwi]
  · rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap, hσ, ← ValuationSubring.mem_comap,
      hfix]
  · have h := htriv _ (ValuationSubring.mem_comap.mp hx)
    rw [← hσ, ← map_sub, ← map_one wi.valuation, ← map_one (algebraMap FL FΩ),
      Standard.valuation_algebraMap_lt_iff rfl, map_one] at h
    exact h

/-- (S7 of step 5.) **Endomorphisms act on a representation of `Pic⁰`.** Let `(D, P)` represent
the rigidified `Pic⁰` of `Y` over a field at the point `x`. For an endomorphism `α` of `Y`, the
pullback of `P` along `α`, normalized along `x`, is classified by an endomorphism `a` of `D`.

`α^* P` is again algebraically trivial on every geometric fibre (algebraic equivalence is
functorial), and normalizing along `x` makes it based; apply the universal property. -/
theorem exists_classifying {κ : Type} [Field κ] {Y : SchFT κ} {x : PicCore.star κ ⟶ Y}
    {D : AGp (Sp κ)} {P : PicCore.Lines Y (PicCore.over D.alg)}
    (r : PicCore.RepresentsZero Y x D P) (α : Y ⟶ Y) :
    ∃ a : D ⟶ D, PicCore.specializeLine _ (PicCore.toOver a.alg) P =
      PicCore.normalize x (PicCore.restrictLine α P) :=
  r.exists_morphism
    ((PicCore.neutral_normalize _ _).mpr (PicCore.Neutral.restrict r.neutral α))
    (PicCore.based_normalize _ _) (by
      simp only [PicCore.IsPrimitive, PicCore.specialize_normalize, PicCore.specialize_restrict,
        r.add, map_add])

/-! ### Bookkeeping -/

-- Keep the pullback functors abstract while manipulating the composite. This avoids
-- unfolding the iterated pullback of the good model when comparing morphisms.
/-- Transport the fibre of an endomorphism along the model and fibre comparisons. -/
def fibreConj {S T U : Scheme.{0}} (H : Over T ⥤ Over U) (G : Over S ⥤ Over U)
    {A : Over T} {Y Z : Over S} {B : Over U} (θ : Y ≅ Z) (e : G.obj Z ≅ B)
    (i : H.obj A ≅ G.obj Y) (F : A ⟶ A) : B ⟶ B :=
  e.inv ≫ G.map θ.inv ≫ i.inv ≫ H.map F ≫ i.hom ≫ G.map θ.hom ≫ e.hom

private lemma fibreConj_eq {S T U : Scheme.{0}} (H : Over T ⥤ Over U) (G : Over S ⥤ Over U)
    {A : Over T} {Y Z : Over S} {B : Over U} (θ : Y ≅ Z) (e : G.obj Z ≅ B)
    (i : H.obj A ≅ G.obj Y) (F : A ⟶ A) (N : Y ⟶ Y)
    (hnat : G.map N ≫ i.inv = i.inv ≫ H.map F) :
    fibreConj H G θ e i F = e.inv ≫ G.map (θ.inv ≫ N ≫ θ.hom) ≫ e.hom := by
  rw [fibreConj, ← Category.assoc i.inv, ← hnat]
  simp only [CategoryTheory.Functor.map_comp, Category.assoc, Iso.inv_hom_id_assoc]

-- Specialize a given extension, so that uniqueness can be applied before taking its fibre.
/-- The special fibre of a given endomorphism of the extended model. -/
def specialEndOfExtension (𝒥X : X.AbelJacobiSystem) {𝒥 : AGp (Spec (.of O))}
    (𝒜 : (ofTC 𝒥X.J).GoodModel O) (θ : 𝒜.sch ≅ 𝒥.over)
    (e : (Over.pullback (Spec.map (CommRingCat.ofHom (residue O)))).obj 𝒥.over ≅
      (𝒥.baseChange (Spec.map (CommRingCat.ofHom (residue O)))).over)
    {L : Type} [Field L] [Algebra K L] {O' : ValuationSubring L}
    (hO' : O'.comap (algebraMap K L) = O)
    (ρ' : O' →+* ResidueField O)
    (hρ' : ρ'.comp (comapRingHom (algebraMap K L) hO') = residue O)
    (F : (goodModelBaseChange 𝒥X 𝒜 hO').sch ⟶ (goodModelBaseChange 𝒥X 𝒜 hO').sch) :
    (𝒥.baseChange (Spec.map (CommRingCat.ofHom (residue O)))).over ⟶
      (𝒥.baseChange (Spec.map (CommRingCat.ofHom (residue O)))).over :=
  fibreConj (Over.pullback (Spec.map (CommRingCat.ofHom ρ')))
    (Over.pullback (Spec.map (CommRingCat.ofHom (residue O))))
    θ e (goodModelBaseChangeFibreIso 𝒥X 𝒜 hO' ρ' hρ') F

/-- Exhibit the extension used in `specialEnd`, together with its generic fibre. -/
lemma exists_specialEnd_eq (𝒥X : X.AbelJacobiSystem) {𝒥 : AGp (Spec (.of O))}
    (𝒜 : (ofTC 𝒥X.J).GoodModel O) (θ : 𝒜.sch ≅ 𝒥.over)
    (e : (Over.pullback (Spec.map (CommRingCat.ofHom (residue O)))).obj 𝒥.over ≅
      (𝒥.baseChange (Spec.map (CommRingCat.ofHom (residue O)))).over)
    {L : Type} [Field L] [Algebra K L] {O' : ValuationSubring L}
    (hO' : O'.comap (algebraMap K L) = O) [IsDiscreteValuationRing O']
    (ρ' : O' →+* ResidueField O)
    (hρ' : ρ'.comp (comapRingHom (algebraMap K L) hO') = residue O)
    (f : 𝒥X.J.baseChange L ⟶ 𝒥X.J.baseChange L) :
    ∃ F, specialEnd 𝒥X 𝒜 θ e hO' ρ' hρ' f =
      specialEndOfExtension 𝒥X 𝒜 θ e hO' ρ' hρ' F ∧
      (goodModelBaseChange 𝒥X 𝒜 hO').IsExtension (goodModelBaseChange 𝒥X 𝒜 hO') f F := by
  refine ⟨_, specialEnd.eq_def 𝒥X 𝒜 θ e hO' ρ' hρ' f, ?_⟩
  exact Classical.choose_spec ((goodModelBaseChange 𝒥X 𝒜 hO').existsUnique_isExtension
    (goodModelBaseChange 𝒥X 𝒜 hO') f).exists

private lemma pullbackCompIso_refl_hom {S T U : Scheme.{0}} {a : U ⟶ T} {b : T ⟶ S}
    {c : U ⟶ S} (h : c = a ≫ b) (Y : Over S) :
    (SAVGoodModel.pullbackCompIso h Y (Iso.refl _)).hom =
      eqToHom (pullback_obj_congr h Y) ≫ ((Over.pullbackComp a b).app Y).hom := by
  rw [SAVGoodModel.pullbackCompIso, Iso.trans_hom, Iso.trans_hom, Functor.mapIso_hom,
    Iso.refl_hom, CategoryTheory.Functor.map_id]
  erw [Category.comp_id]
  rfl

private lemma isMonHom_of_inv {S : Scheme.{0}} {A B : Over S} [MonObj A] [MonObj B]
    (i : A ≅ B) (h : IsMonHom i.inv) : IsMonHom i.hom := by
  have : IsMonHom i.symm.hom := h
  exact inferInstanceAs (IsMonHom i.symm.inv)

private lemma isMonHom_pullbackCompIso_refl {S T U : Scheme.{0}} {a : U ⟶ T} {b : T ⟶ S}
    {c : U ⟶ S} (h : c = a ≫ b) (Y : Over S) [MonObj Y] :
    IsMonHom (SAVGoodModel.pullbackCompIso h Y (Iso.refl _)).hom :=
  @SAVGoodModel.isMonHom_pullbackCompIso _ _ _ _ _ _ h Y _ _ _ (Iso.refl _)
    (inferInstanceAs (IsMonHom (𝟙 ((Over.pullback b).obj Y))))

-- The model's underlying scheme and group law are definitionally the pullbacks.
-- Transport both at once to use the group law on the pullback comparison.
private lemma compIso_isMonHom {S T U : Scheme.{0}} {a : U ⟶ T} {b : T ⟶ S}
    {c : U ⟶ S} (h : c = a ≫ b) (Y : Over S) [MonObj Y] {Z : Over T} [m : MonObj Z]
    (hZ : (Over.pullback b).obj Y = Z)
    (hm : HEq (inferInstance : MonObj ((Over.pullback b).obj Y)) m)
    (i : (Over.pullback a).obj Z ≅ (Over.pullback c).obj Y)
    (hi : HEq (SAVGoodModel.pullbackCompIso h Y (Iso.refl _)).hom i.inv) :
    IsMonHom i.hom := by
  subst hZ
  obtain rfl := eq_of_heq hm
  apply isMonHom_of_inv
  rw [← eq_of_heq hi]
  exact isMonHom_pullbackCompIso_refl h Y

-- The inverse comparison is the pullback along a composite with the identity on the model.
private lemma goodModelBaseChangeFibreIso_inv (𝒥X : X.AbelJacobiSystem)
    (𝒜 : (ofTC 𝒥X.J).GoodModel O) {L : Type} [Field L] [Algebra K L]
    {O' : ValuationSubring L} (hO' : O'.comap (algebraMap K L) = O)
    (ρ' : O' →+* ResidueField O)
    (hρ' : ρ'.comp (comapRingHom (algebraMap K L) hO') = residue O)
    (h : Spec.map (CommRingCat.ofHom (residue O)) = Spec.map (CommRingCat.ofHom ρ') ≫
      Spec.map (CommRingCat.ofHom (comapRingHom (algebraMap K L) hO'))) :
    HEq (SAVGoodModel.pullbackCompIso h 𝒜.sch (Iso.refl _)).hom
      (goodModelBaseChangeFibreIso 𝒥X 𝒜 hO' ρ' hρ').inv := by
  rw [pullbackCompIso_refl_hom]
  exact HEq.rfl

-- Transport the naturality square to the underlying scheme of the good model.
private lemma compIso_naturality {S T U : Scheme.{0}} {a : U ⟶ T} {b : T ⟶ S}
    {c : U ⟶ S} (h : c = a ≫ b) {Y : Over S} {Z : Over T}
    (hZ : (Over.pullback b).obj Y = Z) (N : Y ⟶ Y) (F : Z ⟶ Z)
    (hF : HEq ((Over.pullback b).map N) F)
    {G : Over S ⥤ Over U} {H : Over T ⥤ Over U} (hG : Over.pullback c = G)
    (hH : Over.pullback a = H) (i : G.obj Y ⟶ H.obj Z)
    (hi : HEq (SAVGoodModel.pullbackCompIso h Y (Iso.refl _)).hom i) :
    G.map N ≫ i = i ≫ H.map F := by
  subst hG hH hZ
  obtain rfl := eq_of_heq hF
  obtain rfl := eq_of_heq hi
  exact SAVGoodModel.pullbackCompIso_naturality h (Iso.refl _) (Iso.refl _) N _
    ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- **Special fibres commute with base change.** If `Ν` extends `ν` to `𝒜` over `O`, then the
special fibre of the extension of `ν_L` to `𝒜 ⊗_O O'`, along `ρ'`, is the special fibre of `Ν`:
the base change of `Ν` extends `ν_L`, extensions are unique, and the fibre of `𝒜 ⊗_O O'` along
`ρ'` is `𝒜 ×_O κ` by the pasting of pullbacks, naturally in `Ν`. -/
theorem specialEnd_baseChange (𝒥X : X.AbelJacobiSystem) {𝒥 : AGp (Spec (.of O))}
    (𝒜 : (ofTC 𝒥X.J).GoodModel O) (θ : 𝒜.sch ≅ 𝒥.over)
    (e : (Over.pullback (Spec.map (CommRingCat.ofHom (residue O)))).obj 𝒥.over ≅
      (𝒥.baseChange (Spec.map (CommRingCat.ofHom (residue O)))).over)
    {L : Type} [Field L] [Algebra K L] {O' : ValuationSubring L}
    (hO' : O'.comap (algebraMap K L) = O) [IsDiscreteValuationRing O']
    (ρ' : O' →+* ResidueField O)
    (hρ' : ρ'.comp (comapRingHom (algebraMap K L) hO') = residue O)
    (νE : AbelianVariety.End 𝒥X.J) (Ν : 𝒜.sch ⟶ 𝒜.sch)
    (hΝ : 𝒜.IsExtension 𝒜 (AbelianVariety.End.toHom νE) Ν) :
    specialEnd 𝒥X 𝒜 θ e hO' ρ' hρ'
        (AbelianVariety.End.toHom (AbelianVariety.End.baseChange 𝒥X.J L νE)) =
      e.inv ≫ (Over.pullback (Spec.map (CommRingCat.ofHom (residue O)))).map
        (θ.inv ≫ Ν ≫ θ.hom) ≫ e.hom := by
  let 𝒜' := goodModelBaseChange 𝒥X 𝒜 hO'
  let F : 𝒜'.sch ⟶ 𝒜'.sch :=
    (Over.pullback (Spec.map (CommRingCat.ofHom (comapRingHom (algebraMap K L) hO')))).map Ν
  have hF : 𝒜'.IsExtension 𝒜' (AbelianVariety.Hom.baseChange
      (AbelianVariety.End.toHom νE) L) F :=
    SAVGoodModel.isExtension_baseChange hΝ (algebraMap K L) hO'
      (SAVGoodModel.ofTCBaseChangeIso 𝒥X.J L) (SAVGoodModel.ofTCBaseChangeIso 𝒥X.J L) _
      (SAVGoodModel.pullback_map_ofTCHom_comp_ofTCBaseChangeIso _ L)
  have h : Spec.map (CommRingCat.ofHom (residue O)) = Spec.map (CommRingCat.ofHom ρ') ≫
      Spec.map (CommRingCat.ofHom (comapRingHom (algebraMap K L) hO')) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hρ']
  rw [AbelianVariety.End.toHom_baseChange]
  obtain ⟨F₀, heq, hF₀⟩ := exists_specialEnd_eq 𝒥X 𝒜 θ e hO' ρ' hρ'
    (AbelianVariety.Hom.baseChange (AbelianVariety.End.toHom νE) L)
  rw [heq, hF₀.unique hF, specialEndOfExtension.eq_def]
  apply fibreConj_eq
  apply compIso_naturality h
  · rfl
  · exact HEq.rfl
  · rfl
  · rfl
  · exact goodModelBaseChangeFibreIso_inv 𝒥X 𝒜 hO' ρ' hρ' h

private lemma fibreConj_prod {S T U : Scheme.{0}} (H : Over T ⥤ Over U) (G : Over S ⥤ Over U)
    [H.Monoidal] [G.Monoidal] {A : Over T} [MonObj A] [IsCommMonObj A]
    {Y Z : Over S} [MonObj Y] [MonObj Z] {B : Over U} [MonObj B] [IsCommMonObj B]
    (θ : Y ≅ Z) (e : G.obj Z ≅ B) (i : H.obj A ≅ G.obj Y)
    [IsMonHom i.hom] [IsMonHom θ.hom] [IsMonHom e.hom]
    {M : Type} (s : Finset M) (f : M → (A ⟶ A)) :
    fibreConj H G θ e i (∏ j ∈ s, f j) = ∏ j ∈ s, fibreConj H G θ e i (f j) := by
  let g : (A ⟶ A) →* (B ⟶ B) :=
    { toFun := fibreConj H G θ e i
      map_one' := by
        unfold fibreConj
        rw [Functor.map_one, MonObj.one_comp, MonObj.comp_one, MonObj.comp_one, MonObj.comp_one]
      map_mul' := by
        intro F F'
        unfold fibreConj
        rw [Functor.map_mul, MonObj.mul_comp, MonObj.comp_mul, MonObj.comp_mul, MonObj.comp_mul] }
  exact map_prod g f s

open scoped TauCeti.AlgebraicGeometry.AbelianVariety.Hom in
/-- **Special fibres of sums are products.** The extension of a sum is the product of the
extensions (`GoodModel.IsExtension.prod`, extensions being unique), and pulling back along `ρ'`
and conjugating by isomorphisms of group schemes preserve products. -/
theorem specialEnd_sum (𝒥X : X.AbelJacobiSystem) {𝒥 : AGp (Spec (.of O))}
    (𝒜 : (ofTC 𝒥X.J).GoodModel O) (θ : 𝒜.sch ≅ 𝒥.over)
    (e : (Over.pullback (Spec.map (CommRingCat.ofHom (residue O)))).obj 𝒥.over ≅
      (𝒥.baseChange (Spec.map (CommRingCat.ofHom (residue O)))).over)
    [IsMonHom θ.hom] [IsMonHom e.hom]
    {L : Type} [Field L] [Algebra K L] {O' : ValuationSubring L}
    (hO' : O'.comap (algebraMap K L) = O) [IsDiscreteValuationRing O']
    (ρ' : O' →+* ResidueField O)
    (hρ' : ρ'.comp (comapRingHom (algebraMap K L) hO') = residue O)
    {M : Type} (S : Finset M) (f : M → AbelianVariety.End (𝒥X.J.baseChange L)) :
    specialEnd 𝒥X 𝒜 θ e hO' ρ' hρ' (AbelianVariety.End.toHom (∑ s ∈ S, f s)) =
      ∏ s ∈ S, specialEnd 𝒥X 𝒜 θ e hO' ρ' hρ' (AbelianVariety.End.toHom (f s)) := by
  have h : Spec.map (CommRingCat.ofHom (residue O)) = Spec.map (CommRingCat.ofHom ρ') ≫
      Spec.map (CommRingCat.ofHom (comapRingHom (algebraMap K L) hO')) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hρ']
  let 𝒜' := goodModelBaseChange 𝒥X 𝒜 hO'
  let i := goodModelBaseChangeFibreIso 𝒥X 𝒜 hO' ρ' hρ'
  have hi : IsMonHom i.hom :=
    compIso_isMonHom h 𝒜.sch (Z := 𝒜'.sch) rfl HEq.rfl i
      (goodModelBaseChangeFibreIso_inv 𝒥X 𝒜 hO' ρ' hρ' h)
  choose F hEq hF using fun s ↦ exists_specialEnd_eq 𝒥X 𝒜 θ e hO' ρ' hρ'
    (AbelianVariety.End.toHom (f s))
  obtain ⟨F₀, heq, hF₀⟩ := exists_specialEnd_eq 𝒥X 𝒜 θ e hO' ρ' hρ'
    (∏ s ∈ S, AbelianVariety.End.toHom (f s))
  rw [AbelianVariety.End.toHom_sum, heq, hF₀.unique (SAV.AbVar.GoodModel.IsExtension.prod S hF)]
  simp only [hEq, specialEndOfExtension.eq_def]
  apply fibreConj_prod

private lemma endBaseChange_injective (J : AbelianVariety K) (L : Type) [Field L] [Algebra K L] :
    Function.Injective (AbelianVariety.End.baseChange J L) := by
  intro x y h
  apply AbelianVariety.End.toHom_injective
  apply AbelianVariety.baseChange_injective (L := L)
  simpa only [AbelianVariety.End.toHom_baseChange] using congrArg AbelianVariety.End.toHom h

open TauCeti.AlgebraicGeometry.AbelianVariety in
private lemma endBaseChange_tower (J : AbelianVariety K) {Ω : Type} [Field Ω] [Algebra K Ω]
    (L : IntermediateField K Ω) (f : AbelianVariety.End J) :
    AbelianVariety.End.congr (avTowerIso L Ω J)
      (AbelianVariety.End.baseChange _ Ω (AbelianVariety.End.baseChange J L f)) =
        AbelianVariety.End.baseChange J Ω f := by
  apply AbelianVariety.End.toHom_injective
  rw [AbelianVariety.End.toHom_congr, Iso.inv_comp_eq]
  simp only [AbelianVariety.End.toHom_baseChange]
  apply Hom.toOverHom_injective
  simp only [Hom.toOverHom_comp, Hom.toOverHom_baseChange, toOverHom_avTowerIso_hom]
  exact towerIso_hom_naturality (Hom.toOverHom _)

-- Compare the two Abel–Jacobi maps over the intermediate field, using the projections
-- to the original Jacobian and to the spectrum of the intermediate field.
private lemma abelJacobi_tower_fst (𝒥X : X.AbelJacobiSystem) {Ω : Type} [Field Ω] [Algebra K Ω]
    (L : IntermediateField K Ω) (y : X.Point L) :
    (𝒥X.abelJacobi Ω (extendPoint L.val y)).left ≫ (avTowerOver L Ω 𝒥X.J).inv.left ≫
      baseChangeFst (𝒥X.J.baseChange L) Ω =
        baseChangeProj X.toOver L.val ≫ (𝒥X.abelJacobi L y).left := by
  apply av_ext (L := L)
  · simp only [Category.assoc, avTowerOver_inv_fst]
    exact (𝒥X.abelJacobi_baseChange L Ω L.val _ _ (extendPoint_left_baseChangeProj L.val y)).symm
  · simp only [Category.assoc, left_baseChangeFst_hom, Over.w, Over.w_assoc, baseChangeProj_hom]
    rfl

open TauCeti.AlgebraicGeometry.AbelianVariety in
private lemma autAction_tower (𝒥X : X.AbelJacobiSystem) {Ω : Type} [Field Ω] [Algebra K Ω]
    (L : IntermediateField K Ω) (τ : Aut (X.baseChange Ω)) (τL : Aut (X.baseChange L))
    (hτ : τ.hom.left ≫ baseChangeProj X.toOver L.val =
      baseChangeProj X.toOver L.val ≫ τL.hom.left)
    (y₀ : X.Point Ω) (y : X.Point L) :
    AbelianVariety.End.congr (avTowerIso L Ω 𝒥X.J)
      (AbelianVariety.End.baseChange _ Ω (𝒥X.autAction L y τL)) =
        𝒥X.autAction Ω y₀ τ := by
  let z : X.Point Ω := extendPoint L.val y
  have hz : (z ≫ τ.hom).left ≫ baseChangeProj X.toOver L.val =
      Spec.map (CommRingCat.ofHom L.val.toRingHom) ≫ (y ≫ τL.hom).left := by
    rw [Over.comp_left, Over.comp_left, Category.assoc, hτ, ← Category.assoc,
      extendPoint_left_baseChangeProj L.val y, Category.assoc]
  rw [𝒥X.autAction_eq Ω y₀ z]
  apply AbelianVariety.End.toHom_injective
  rw [AbelianVariety.End.toHom_congr, AbelianVariety.End.toHom_baseChange,
    𝒥X.autAction_apply, 𝒥X.autAction_apply]
  apply (𝒥X.isAlbanese Ω z).hom_ext
  rw [𝒥X.abelJacobi_pushforwardAt, Hom.toOverHom_comp, Hom.toOverHom_comp,
    toOverHom_avTowerIso_inv, toOverHom_avTowerIso_hom]
  ext1
  apply av_ext (L := Ω)
  · have hL := congrArg Over.Hom.left (𝒥X.abelJacobi_pushforwardAt 𝒥X L τL.hom y)
    simp only [Over.comp_left] at hL
    simp only [Over.comp_left, Category.assoc, avTowerOver_hom_fst, toOverHom_baseChange_fst_assoc]
    rw [reassoc_of% (abelJacobi_tower_fst 𝒥X L y), reassoc_of% hL,
      ← 𝒥X.abelJacobi_baseChange L Ω L.val _ _ hz, reassoc_of% hτ]
  · rw [Over.w, Over.w]

/-- **`ν_L = Σ_s τ_{s,L,*}`.** If `ν_Ω = Σ_s τ_{s,*}` for finitely many automorphisms `τ_s` of
`X_Ω` that are base changes of automorphisms `τ_{s,L}` of `X_L`, then `ν_L = Σ_s τ_{s,L,*}`.

The coherent Abel–Jacobi maps identify the base change of `τ_{s,L,*}` with `τ_{s,*}` under the
tower isomorphism (`autAction_tower`). The same holds for `ν_L` and `ν_Ω` by naturality. Now use
injectivity of base change along `Ω/L`. -/
theorem baseChange_eq_sum_autAction (𝒥X : X.AbelJacobiSystem) {Ω : Type} [Field Ω]
    [IsAlgClosed Ω] [Algebra K Ω] (L : IntermediateField K Ω) {M : Type} [Fintype M]
    (τ : M → Aut (X.baseChange Ω)) (τL : M → Aut (X.baseChange L))
    (hτL : ∀ s, (τ s).hom.left ≫ baseChangeProj X.toOver L.val =
      baseChangeProj X.toOver L.val ≫ (τL s).hom.left)
    (y₀ : X.Point Ω) (y : X.Point L) (νE : AbelianVariety.End 𝒥X.J)
    (hνE : AbelianVariety.End.baseChange 𝒥X.J Ω νE = ∑ᶠ s, 𝒥X.autAction Ω y₀ (τ s)) :
    AbelianVariety.End.baseChange 𝒥X.J L νE = ∑ s, 𝒥X.autAction L y (τL s) := by
  apply endBaseChange_injective _ Ω
  apply (AbelianVariety.End.congr (avTowerIso L Ω 𝒥X.J)).injective
  rw [endBaseChange_tower, hνE, finsum_eq_sum_of_fintype, map_sum, map_sum]
  exact Finset.sum_congr rfl fun s _ ↦ (autAction_tower 𝒥X L _ _ (hτL s) y₀ y).symm

/-- **Infinitely many automorphisms.** If `M` is infinite, both sides of the action law of step 5
are `0`. In a nontrivial endomorphism ring the automorphisms act by units, so the sum has
infinite support and vanishes by the convention of `finsum`. Otherwise it vanishes automatically.
Injectivity of base change gives `ν = 0`, hence `Ν` is the trivial homomorphism by uniqueness of
extensions over the DVR. Thus `A = 0`, and `Nat.card M` is zero as well. -/
theorem action_of_infinite [IsDiscreteValuationRing O] (𝒥X : X.AbelJacobiSystem)
    (hF : IsCurveFunctionField K F) (ηX : SAV.spec K F ⟶ X.toOver)
    (hη : Flat ηX.left ∧ Mono ηX.left)
    (hg : 2 ≤ TauCeti.genus K F) {𝒥 : AGp (Spec (.of O))} (𝒜 : (ofTC 𝒥X.J).GoodModel O)
    (θ : 𝒜.sch ≅ 𝒥.over)
    (e : (Over.pullback (Spec.map (CommRingCat.ofHom (residue O)))).obj 𝒥.over ≅
      (𝒥.baseChange (Spec.map (CommRingCat.ofHom (residue O)))).over)
    [IsMonHom θ.hom] [IsMonHom e.hom] {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra K Ω]
    (M : Type) [Infinite M] (τ : M → Aut (X.baseChange Ω)) (y₀ : X.Point Ω)
    (νE : AbelianVariety.End 𝒥X.J)
    (hνE : AbelianVariety.End.baseChange 𝒥X.J Ω νE = ∑ᶠ s, 𝒥X.autAction Ω y₀ (τ s))
    (Ν : 𝒜.sch ⟶ 𝒜.sch) (hΝ : 𝒜.IsExtension 𝒜 (AbelianVariety.End.toHom νE) Ν)
    (A : 𝒥.baseChange (Spec.map (CommRingCat.ofHom (residue O))) ⟶
      𝒥.baseChange (Spec.map (CommRingCat.ofHom (residue O))))
    (hA : A.asOver = e.inv ≫ (Over.pullback (Spec.map (CommRingCat.ofHom (residue O)))).map
      (θ.inv ≫ Ν ≫ θ.hom) ≫ e.hom)
    {D' : AGp (Sp (ResidueField O))}
    (φ : 𝒥.baseChange (Spec.map (CommRingCat.ofHom (residue O))) ⟶ D')
    (ψ : D' ⟶ 𝒥.baseChange (Spec.map (CommRingCat.ofHom (residue O)))) :
    A ≫ φ = Nat.card M • φ ∧ ψ ≫ A = Nat.card M • ψ := by
  clear hF hη hg
  have hzero : νE = 0 := by
    apply endBaseChange_injective _ Ω
    rw [map_zero, hνE]
    cases subsingleton_or_nontrivial (AbelianVariety.End (𝒥X.J.baseChange Ω)) with
    | inl h => exact Subsingleton.elim _ _
    | inr h =>
      apply finsum_of_infinite_support
      apply Set.infinite_univ.mono
      intro s _
      exact ((Group.isUnit (τ s)).map (𝒥X.autAction Ω y₀)).ne_zero
  rw [hzero, AbelianVariety.End.toHom_zero] at hΝ
  have hAz : A = 0 := by
    apply AGp.asOver_injective
    rw [hA, hΝ.unique (𝒜.isExtension_one 𝒜), MonObj.one_comp, MonObj.comp_one,
      Functor.map_one, MonObj.one_comp, MonObj.comp_one]
    symm
    simpa using AGp.asOver_add (0 : _ ⟶ _) (0 : _ ⟶ _)
  simp [hAz, Nat.card_eq_zero_of_infinite]

end SectionConjecture.SmoothProjCurve
