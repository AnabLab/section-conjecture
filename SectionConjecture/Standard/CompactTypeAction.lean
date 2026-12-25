import SectionConjecture.Standard.CurveNormalModels
import SectionConjecture.Standard.RelativePicGluing
import SectionConjecture.Standard.CurveAutDescent
import SectionConjecture.Foundations.DeckAction
import SectionConjecture.AbelianVarieties.GoodReductionHom
import SectionConjecture.AbelianVarieties.GoodModelBaseChangeAV
import TauCeti.AlgebraicGeometry.AbelianVariety.End.BaseChange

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
  sorry

/-- (S1 of step 5, function fields.) **The function field of `X_L` inside `F_Ω`.** Let
`L ⊆ Ω` be a finite extension of `K` and `τ_{s,L}` automorphisms of `X_L` whose base changes are the
`τ_s`. Then the function field `F_L` of `X_L` embeds in `F_Ω`, compatibly with the generic points
and with `F ⊆ F_L`, and `τ_{s,F}` restricts to the automorphism `τ_{s,F_L}` of `F_L` induced by
`τ_{s,L}`.

`F_L` is generated by `F` and `L` (`X` is geometrically integral); `τ_{s,F}` preserves it because
`τ_s` comes from `X_L`. -/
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
  sorry

/-- (S2 of step 5.) **The valuation ring of a finite extension.** Let `O` be a henselian discrete
valuation ring of a field `K` of characteristic `0` with algebraically closed residue field `κ`,
`L/K` finite and `O' ⊆ L` a valuation subring over `O`. Then `O'` is a henselian discrete valuation
ring, and its residue field is `κ`: it is algebraically closed, separable over `κ`, and there is
`ρ' : O' → κ` over the residue map of `O`.

`L/K` is separable, so `O'` is finite over `O`, local as `O` is henselian, hence a discrete
valuation ring and henselian. Its residue field is finite over the algebraically closed `κ`
(roed-math on #2313). -/
theorem comap_finite_facts [CharZero K] [IsDiscreteValuationRing O] [HenselianLocalRing O]
    [IsAlgClosed (ResidueField O)] {L : Type} [Field L] [Algebra K L] [FiniteDimensional K L]
    {O' : ValuationSubring L} (hO' : O'.comap (algebraMap K L) = O) :
    IsDiscreteValuationRing O' ∧ HenselianLocalRing O' ∧ IsAlgClosed (ResidueField O') ∧
      (letI := FundamentalInequality.residueAlgebra hO'
       Algebra.IsSeparable (ResidueField O) (ResidueField O')) ∧
      ∃ ρ' : O' →+* ResidueField O, ρ'.comp (comapRingHom (algebraMap K L) hO') = residue O := by
  sorry

/-! ### The components of the base change and the extension of automorphisms -/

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
  sorry

/-- (S5 of step 5.) **Automorphisms permute the components.** Let `𝒳` be a normal model over a
henselian DVR with algebraically closed residue field whose components are exactly the centres of
the distinct valuations `v_j` (ramification index `1`, function fields of positive genus,
`Σ_j g(κ(v_j)) = g(F)`). Then every automorphism `τ` of `X` maps component valuations to component
valuations: this is the hypothesis `hV` of N5a (`NormalModel.exists_extend_aut`).

A component valuation `u` is some `v_j`. As `τ` is `K`-linear, `u ∘ τ_F` is a valuation over `O`
with ramification index `1` and residue field `κ`-isomorphic to `κ(u)`, of the same positive genus.
By the first missing step of #2313 (`NormalModel.exists_isComponentValuation_of_genus_pos`) it is a
component valuation. -/
theorem NormalModel.isComponentValuation_comap_aut [CharZero K] [IsDiscreteValuationRing O]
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
    (τ : Aut X.toOver) (τF : F ≃ₐ[K] F) (hτ : ηX ≫ τ.hom = SAV.specMap τF.toAlgHom ≫ ηX) :
    ∀ u ξ, 𝒳.IsComponentValuation ηX u ξ →
      ∃ ξ', 𝒳.IsComponentValuation ηX (u.comap (τF : F →+* F)) ξ' := by
  sorry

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
  sorry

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

/-! ### The comparisons -/

/-- (S8 and S10 of step 5.) **The comparisons `θ` and `e`, and the special fibre of `τ_*`.**
Assume the setting of `NormalModel.action_specialFibre`: `𝒳` is a normal model whose components
are the `v_j` (`e = 1`, positive genus, `Σ_j g(κ(v_j)) = g(F)`), `(𝒥, P)` represents its
rigidified relative `Pic⁰` along the section `s`, `𝒜` is a good model of `J`, and `(𝒥_κ, P₀)`
represents `Pic⁰` of `𝒳_κ` at `x`. Then there are isomorphisms of group schemes `θ : 𝒜 ≅ 𝒥` and
`e : 𝒥 ×_O κ ≅ 𝒥_κ` such that, for every finite extension `L` of `K`, valuation subring `O' ⊆ L`
over `O` (a DVR), `ρ' : O' → κ` over the residue map, `L`-point `y` and automorphism `τ_L` of `X_L`
extending to an automorphism `T` of `𝒳 ⊗_O O'`: if `α` is the special fibre of `T⁻¹` and `a`
classifies the normalized pullback of `P₀` along `α` (S7), then the special fibre of the extension
of `τ_{L,*}` is `a` (`specialEnd`).

**`𝒥` is an abelian scheme.** The special fibre `𝒳_κ` is reduced, as every component has `e = 1`,
and `h¹(𝒳_κ) = g(F) = Σ_j g(κ(v_j))` (`hsum`), so it is a tree of smooth curves and its `Pic⁰`,
which is `𝒥_κ` by `r₀`, is a direct factor of the product of the Jacobians of the components
(`ReducedCurve.exists_picZero_splitting`, #2231). So `𝒥_κ` is proper (`AGp.isProper_of_sum_eq_id`),
hence `𝒥` is proper (N3); it is smooth with connected fibres by P1′. Without `hsum` the statement is
false: representing `Pic⁰` does not make `𝒥` proper. For `y² = x⁵ − t¹⁰` over `ℂ[[t]]` the Jacobian
has good reduction, but `𝒥_κ` is the generalized Jacobian of the cuspidal curve `y² = x⁵`, which is
unipotent, so `𝒜` and `𝒥` are not isomorphic (riccardobrasca on #2458).

**The choices.** They are made once, over `O`, before `L` and `τ_L` are given; that is why the
statement holds for all of them at once.
* `θ` is the unique extension to the good models `𝒜` and `𝒥` (homomorphisms of abelian schemes
  extend uniquely, BLR 1.2/8) of the
  isomorphism `J ≅ 𝒥_K` of Albanese varieties under which the Abel–Jacobi map of `X` at the
  generic point `s_K` of the section is the map classifying the normalized family `𝒪(z − s_K)`
  (`isAbelianVariety_albanese` of `PicCore`, `AbelJacobiSystem.isAlbanese`). This identification
  is unique, as Albanese varieties are unique up to unique isomorphism.
* `e` is the comparison under which the base change of `P` to `𝒳_κ`, normalized along `x`, is
  `P₀`; it is unique by the universal property of `P₀`.

**Why the compatibility follows.** Base change of `θ` to `L` is the identification for `X_L` at
the image of `s_K` (`AbelJacobiSystem.abelJacobi_baseChange` and uniqueness of Albanese
identifications), so it does not depend on `L` beyond base change. Under it `τ_{L,*}` is the map
classifying the normalized `(τ_L⁻¹)^* P_L` (roed-math on #2313: `α(τx) = (τ⁻¹)^* α(x) + const`).
Its unique extension to `𝒥 ⊗ O'` is the map classifying the normalized `(T⁻¹)^* P_{O'}`, as both
are homomorphisms of abelian schemes with the same generic fibre. Its fibre along `ρ'` classifies
the pullback of `P_κ` along `α`, normalized along the image of `s`; the classifying map does not
depend on the normalization point (two normalizations differ by a line bundle from the base), so
through `e` it is `a`. The first version of step 5 took `θ` and `e` as arbitrary inputs, for which
this fails (riccardobrasca on #2321).

This needs further decomposition: the Albanese comparison over `K` and its base change; the
relative `Pic⁰` of `𝒳 ⊗ O'` as the base change of `(𝒥, P)`; independence of the normalization
point; and the special fibre of the classifying map. -/
theorem NormalModel.exists_comparisons [CharZero K] [IsDiscreteValuationRing O]
    [HenselianLocalRing O] [IsAlgClosed (ResidueField O)] (𝒳 : X.NormalModel O)
    (𝒥X : X.AbelJacobiSystem) (ηX : SAV.spec K F ⟶ X.toOver) (hη : Flat ηX.left ∧ Mono ηX.left)
    (hF : IsCurveFunctionField K F) (hg : 2 ≤ TauCeti.genus K F) {V : Type} [Fintype V]
    (v : V → ValuationSubring F) (hinj : Function.Injective v)
    (hv : ∀ i, (v i).comap (algebraMap K F) = O)
    (he : ∀ i, ∀ x : F, x ≠ 0 → ∃ c : K, (v i).valuation x = (v i).valuation (algebraMap K F c))
    (hκ : ∀ i, letI := FundamentalInequality.residueAlgebra (hv i)
      TauCeti.IsFunctionField (ResidueField O) (ResidueField (v i)))
    (hpos : ∀ i, 0 < (letI := FundamentalInequality.residueAlgebra (hv i)
      TauCeti.genus (ResidueField O) (ResidueField (v i))))
    (hsum : ∑ i, (letI := FundamentalInequality.residueAlgebra (hv i)
      TauCeti.genus (ResidueField O) (ResidueField (v i))) = TauCeti.genus K F)
    (hcomp : ∀ i, ∃ ζ, 𝒳.IsComponentValuation ηX (v i) ζ)
    (hall : ∀ ζ, 𝒳.IsComponentPoint ζ → ∃ i, 𝒳.IsComponentValuation ηX (v i) ζ)
    {s : SFT.base _ ⟶ 𝒳.toSFT} {𝒥 : AGp (Spec (.of O))}
    {P : RelPic.Lines 𝒳.toSFT (RelPic.over 𝒥.alg)} (r : RelPic.RepresentsZero 𝒳.toSFT s 𝒥 P)
    (𝒜 : (ofTC 𝒥X.J).GoodModel O)
    {x : PicCore.star (ResidueField O) ⟶ RelPic.specialFibre 𝒳.toSFT}
    {P₀ : PicCore.Lines (RelPic.specialFibre 𝒳.toSFT)
      (PicCore.over (𝒥.baseChange (Spec.map (CommRingCat.ofHom (residue O)))).alg)}
    (r₀ : PicCore.RepresentsZero (RelPic.specialFibre 𝒳.toSFT) x
      (𝒥.baseChange (Spec.map (CommRingCat.ofHom (residue O)))) P₀) :
    ∃ (θ : 𝒜.sch ≅ 𝒥.over)
      (e : (Over.pullback (Spec.map (CommRingCat.ofHom (residue O)))).obj 𝒥.over ≅
        (𝒥.baseChange (Spec.map (CommRingCat.ofHom (residue O)))).over),
      IsMonHom θ.hom ∧ IsMonHom e.hom ∧
      ∀ (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L] (O' : ValuationSubring L)
        (hO' : O'.comap (algebraMap K L) = O) [IsDiscreteValuationRing O']
        (ρ' : O' →+* ResidueField O)
        (hρ' : ρ'.comp (comapRingHom (algebraMap K L) hO') = residue O)
        (h7 : IsIntegral (pullback 𝒳.sch.hom
            (Spec.map (CommRingCat.ofHom (FundamentalInequality.toMap hO')))) ∧
          OAI.NumericalDimensionOne.StalkwiseNormal (pullback 𝒳.sch.hom
            (Spec.map (CommRingCat.ofHom (FundamentalInequality.toMap hO')))))
        (y : X.Point L) (τL : Aut (X.baseChange L)) (T : Aut (𝒳.baseChange hO' h7).sch),
        (genericFibre O').map T.hom ≫ (𝒳.baseChange hO' h7).generic.hom =
          (𝒳.baseChange hO' h7).generic.hom ≫ τL.hom →
        ∀ (α : RelPic.specialFibre 𝒳.toSFT ⟶ RelPic.specialFibre 𝒳.toSFT) [IsIso α],
          α.hom ≫ 𝒳.specialFibreToBaseChange hO' ρ' hρ' =
            𝒳.specialFibreToBaseChange hO' ρ' hρ' ≫ T.inv.left →
        ∀ a : 𝒥.baseChange (Spec.map (CommRingCat.ofHom (residue O))) ⟶
            𝒥.baseChange (Spec.map (CommRingCat.ofHom (residue O))),
          PicCore.specializeLine _ (PicCore.toOver a.alg) P₀ =
            PicCore.normalize x (PicCore.restrictLine α P₀) →
          specialEnd 𝒥X 𝒜 θ e hO' ρ' hρ' (AbelianVariety.End.toHom (𝒥X.autAction L y τL)) =
            a.asOver := by
  sorry

/-! ### Bookkeeping -/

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
  sorry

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
  sorry

/-- **`ν_L = Σ_s τ_{s,L,*}`.** If `ν_Ω = Σ_s τ_{s,*}` for finitely many automorphisms `τ_s` of
`X_Ω` that are base changes of automorphisms `τ_{s,L}` of `X_L`, then `ν_L = Σ_s τ_{s,L,*}`.

`τ_{s,L,*}` base changes to `τ_{s,*}` (`autAction_baseChange_avTowerIso`, after moving base points
with `autAction_eq`), `ν_L` base changes to `ν_Ω`, and base change of endomorphisms along the field
extension `Ω/L` is injective. -/
theorem baseChange_eq_sum_autAction (𝒥X : X.AbelJacobiSystem) {Ω : Type} [Field Ω]
    [IsAlgClosed Ω] [Algebra K Ω] (L : IntermediateField K Ω) {M : Type} [Fintype M]
    (τ : M → Aut (X.baseChange Ω)) (τL : M → Aut (X.baseChange L))
    (hτL : ∀ s, (τ s).hom.left ≫ baseChangeProj X.toOver L.val =
      baseChangeProj X.toOver L.val ≫ (τL s).hom.left)
    (y₀ : X.Point Ω) (y : X.Point L) (νE : AbelianVariety.End 𝒥X.J)
    (hνE : AbelianVariety.End.baseChange 𝒥X.J Ω νE = ∑ᶠ s, 𝒥X.autAction Ω y₀ (τ s)) :
    AbelianVariety.End.baseChange 𝒥X.J L νE = ∑ s, 𝒥X.autAction L y (τL s) := by
  sorry

/-- **Infinitely many automorphisms.** If `M` is infinite, both sides of the action law of step 5
are `0`. The automorphisms `τ_{s,*}` are nonzero (`J ≠ 0` as `g ≥ 2`), so the finite sum has
infinite support and is `0` by convention; then `ν = 0` (base change of endomorphisms is
injective), its extension `Ν` is the trivial homomorphism (`GoodModel.IsExtension.unique`, `O` being
a DVR), so `A = 0`, while `|M| = 0` by the
convention of `Nat.card`. -/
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
  sorry

end SectionConjecture.SmoothProjCurve
