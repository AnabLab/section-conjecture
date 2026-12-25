import SectionConjecture.Standard.CurveNormalModels
import SectionConjecture.Standard.RelativePicChart
import SectionConjecture.Standard.RelativePicZero
import SectionConjecture.Foundations.DeckAction
import SectionConjecture.AbelianVarieties.GoodReductionHom
import TauCeti.AlgebraicGeometry.AbelianVariety.End.BaseChange

/-!
# The action of automorphisms on the special fibre (step 5 of #2313)

This file splits `SmoothProjCurve.NormalModel.action_specialFibre` (#2398), step 5 of the
compact-type reduction in `Standard/CompactTypeModel.lean`, along its proof outline. There `O` is
a henselian discrete valuation ring of a field `K` of characteristic `0` with algebraically closed
residue field `κ`, `𝒳` is a normal model of a curve `X` over `K` whose components are the centres
of valuations `v_i`, `𝒥` with `P` represents the relative `Pic⁰` of `𝒳` at a section `s`, `𝒜` is a
good model of the Jacobian `J` of `X`, and `D = 𝒥_κ` with `P₀` represents the `Pic⁰` of the
special fibre `𝒳_κ` at a point `x`.

* `NormalModel.ReducesTo`: an automorphism `τ` of `X_Ω` reduces to an endomorphism `α` of `𝒳_κ` if
  it extends to `𝒳 ⊗ O'`, `O' = W ∩ K'` for a finite extension `K'` of `K` in `Ω`, with special
  fibre `α`.
* `NormalModel.IsAutEquivariant`: under `θ : 𝒜 ≅ 𝒥`, `τ_*` is the endomorphism classifying the
  pullback of `P` along `τ⁻¹`, normalized along `s`, after every base change.
* `NormalModel.comp_eq_of_reducesTo`: if `τ` fixes `w_i`, acts trivially on `κ(w_i)` and reduces
  to `α`, then `ν_i α = ν_i`.
* `PicCore.RepresentsZero.exists_normalize_restrictLine`: the pullback of `P₀` along an
  endomorphism of `𝒳_κ`, normalized along `x`, is classified by an endomorphism `a` of `D`.
* `NormalModel.eq_finsum_of_reducesTo`: the endomorphism `A` of `D` given by an extension `Ν` of
  `ν` with `ν_Ω = Σ_s τ_{s,*}` is `Σ_s a_s`.

The other two pieces use goals of `Standard/CompactTypeModel.lean`, so they are stated there:
`NormalModel.exists_comparisons` gives the comparisons `θ` and `e : 𝒥 ×_O κ ≅ D` with their
defining properties, and `NormalModel.exists_reducesTo` the descent and extension of automorphisms.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing TauCeti
  TauCeti.AlgebraicGeometry
open OAI.NumberTheory.Transcendence OAI.AlgebraicGeometry.FunctionFieldBSD
open scoped MonObj CategoryTheory.Obj

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore.RepresentsZero

/-- **The classifying map of a normalized pullback.** If `D` with `P` represents the rigidified
`Pic⁰` of `X` at `x`, then for every endomorphism `β` of `X` the pullback of `P` along `β`,
normalized along `x`, is classified by an endomorphism of `D`: it is neutral, based at `x` and
primitive, as `P` is (`RepresentsZero.exists_morphism`). -/
theorem exists_normalize_restrictLine {k : Type} [Field k] {X : SchFT k} {x : star k ⟶ X}
    {D : AGp (Sp k)} {P : Lines X (PicCore.over D.alg)} (r : RepresentsZero X x D P)
    (β : X ⟶ X) :
    ∃ a : D ⟶ D, specializeLine X (toOver a.alg) P = normalize x (restrictLine β P) :=
  r.exists_morphism ((neutral_normalize x _).mpr (Neutral.restrict r.neutral β))
    (based_normalize x _)
    (by rw [IsPrimitive, specialize_normalize, specialize_normalize, specialize_normalize,
      specialize_restrict, specialize_restrict, specialize_restrict, r.add, map_add, map_add])

end OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore.RepresentsZero

namespace SectionConjecture.SmoothProjCurve

variable {K : Type} [Field K] {O : ValuationSubring K} {X : SmoothProjCurve K}
  {F : Type} [Field F] [Algebra K F]

/-- **`τ` reduces to `α`.** Let `W` be a valuation subring of a field `Ω ⊇ K` over `O`. An
automorphism `τ` of `X_Ω` reduces to the endomorphism `α` of the special fibre `𝒳_κ` if, for some
finite extension `K'` of `K` in `Ω` with `O' = W ∩ K'`, `τ` extends to an automorphism `T` of
`𝒳 ⊗_O O'` whose special fibre is `α`.

The generic fibre is compared through the map `j : X_Ω → 𝒳 ⊗_O O'` given by
`X_Ω → X ≅ 𝒳_K → 𝒳` and `X_Ω → Spec Ω → Spec O'`. The special fibre is compared through the map
`k : 𝒳_κ → 𝒳 ⊗_O O'` given by `𝒳_κ → 𝒳` and a point `σ : Spec κ → Spec O'` over the closed point
of `Spec O`. When `κ` is algebraically closed, `κ` is the residue field of `O'`, so `σ` is unique
and `k` identifies `𝒳_κ` with the special fibre of `𝒳 ⊗_O O'`. -/
def NormalModel.ReducesTo (𝒳 : X.NormalModel O) {Ω : Type} [Field Ω] [Algebra K Ω]
    (W : ValuationSubring Ω) (τ : Aut (X.baseChange Ω))
    (α : RelPic.specialFibre 𝒳.toSFT ⟶ RelPic.specialFibre 𝒳.toSFT) : Prop :=
  ∃ (K' : IntermediateField K Ω) (_ : FiniteDimensional K K')
    (hO' : (W.comap (algebraMap K' Ω)).comap (algebraMap K K') = O)
    (T : Aut ((Over.pullback (Spec.map (CommRingCat.ofHom
      (FundamentalInequality.toMap hO')))).obj 𝒳.sch))
    (j : (X.baseChange Ω).left ⟶ ((Over.pullback (Spec.map (CommRingCat.ofHom
      (FundamentalInequality.toMap hO')))).obj 𝒳.sch).left)
    (σ : Spec (.of (ResidueField O)) ⟶ Spec (.of (W.comap (algebraMap K' Ω))))
    (k : (RelPic.specialFibre 𝒳.toSFT).X ⟶ ((Over.pullback (Spec.map (CommRingCat.ofHom
      (FundamentalInequality.toMap hO')))).obj 𝒳.sch).left),
    j ≫ pullback.fst _ _ = pullback.fst _ _ ≫ 𝒳.generic.inv.left ≫ pullback.fst _ _ ∧
    j ≫ pullback.snd _ _ = (X.baseChange Ω).hom ≫ Spec.map (CommRingCat.ofHom
      ((algebraMap K' Ω).comp (W.comap (algebraMap K' Ω)).subtype)) ∧
    σ ≫ Spec.map (CommRingCat.ofHom (FundamentalInequality.toMap hO')) =
      Spec.map (CommRingCat.ofHom (residue O)) ∧
    k ≫ pullback.fst _ _ = pullback.fst _ _ ∧
    k ≫ pullback.snd _ _ = (RelPic.specialFibre 𝒳.toSFT).π ≫ σ ∧
    τ.hom.left ≫ j = j ≫ T.hom.left ∧ α.hom ≫ k = k ≫ T.hom.left

/-- **`θ` is equivariant for the automorphisms of `X`.** Let `𝒥` with `P` represent the relative
`Pic⁰` of `𝒳` at the section `s`, and `θ : 𝒜 ≅ 𝒥` for a good model `𝒜` of the Jacobian `J`. Let
`L` be a field over `K`, `u : Spec L → Spec K → Spec O`, and:
* `θ_L : J_L ≅ 𝒥_L` the base change of `θ` along `u`, through `𝒜.generic : 𝒜_K ≅ J`;
* `c` the cartesian square `X_L → X ≅ 𝒳_K → 𝒳` over `u`, `P_L` the base change of `P` along `c`
  (`RelPic.baseLine`), a family on `X_L ×_L 𝒥_L`, and `y` the `L`-point of `X_L` over `s`.

Then for every automorphism `τ` of `X_L`, `θ_L` carries `τ_*` (`AbelJacobiSystem.autAction`) to
the endomorphism `b` of `𝒥_L` classifying the pullback of `P_L` along `τ⁻¹`, normalized along
`y`: `τ_* ≫ θ_L = θ_L ≫ b`, in diagrammatic order.

The square `c`, the point `y` and the isomorphism `θ_L` are determined by the equations below;
they are universally quantified, so that no construction of them is fixed here. -/
def NormalModel.IsAutEquivariant (𝒳 : X.NormalModel O) (𝒥X : X.AbelJacobiSystem)
    (s : SFT.base _ ⟶ 𝒳.toSFT) {𝒥 : AGp (Spec (.of O))}
    (P : RelPic.Lines 𝒳.toSFT (RelPic.over 𝒥.alg)) {𝒜 : (ofTC 𝒥X.J).GoodModel O}
    (θ : 𝒜.sch ≅ 𝒥.over) : Prop :=
  ∀ (L : Type) [Field L] [Algebra K L]
    (c : SFT.Cart (Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap O K))) (X.sftBaseChange L) 𝒳.toSFT),
    c.hom = pullback.fst _ _ ≫ 𝒳.generic.inv.left ≫ pullback.fst _ _ →
    ∀ y : PicCore.star L ⟶ X.sftBaseChange L,
      y.hom ≫ c.hom = (Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap O K))) ≫ s.hom →
    ∀ θL : (ofTC (𝒥X.J.baseChange L)).sch ≅
        (𝒥.baseChange (Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫
          Spec.map (CommRingCat.ofHom (algebraMap O K)))).over,
      θL.hom = (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K L)))).map
          𝒜.generic.inv ≫ (Over.pullbackComp _ _).inv.app 𝒜.sch ≫ (Over.pullback _).map θ.hom →
    ∀ (τ : Aut (X.baseChange L)) (y₀ : X.Point L)
      (b : 𝒥.baseChange (Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫
          Spec.map (CommRingCat.ofHom (algebraMap O K))) ⟶
        𝒥.baseChange (Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫
          Spec.map (CommRingCat.ofHom (algebraMap O K)))),
      PicCore.specializeLine _ (PicCore.toOver b.alg) (RelPic.baseLine c (𝒥.cart _).alg P) =
          PicCore.normalize y (PicCore.restrictLine ⟨τ.inv.left, Over.w τ.inv⟩
            (RelPic.baseLine c (𝒥.cart _).alg P)) →
        θL.hom ≫ b.asOver = ofTCHom (AbelianVariety.End.toHom (𝒥X.autAction L y₀ τ)) ≫ θL.hom

/-- (Step 5 of #2313, the special fibre of `T_s` in the outline of
`NormalModel.action_specialFibre`.) **The reduction of an automorphism acting trivially on a
residue field.** Let `ν : C → 𝒳_κ` reach the generic point `ζ` of the component of `𝒳` with
valuation `v`, and let `w` be a valuation of the function field `F_Ω` of `X_Ω` over `v` and `W`.
If the automorphism `τ` of `X_Ω`, acting on `F_Ω` by `τ_F`, fixes `w` and acts trivially on
`κ(w)`, and `τ` reduces to `α` (`NormalModel.ReducesTo`), then `ν α = ν`.

Proof outline. Let `T` on `𝒳' = 𝒳 ⊗_O O'` extend `τ`, with special fibre `α`. `O'` is a discrete
valuation ring with residue field `κ`, so `𝒳'` is normal
(`NormalModel.isIntegral_stalkwiseNormal_baseChange`, N7) with special fibre `𝒳_κ`, and the point
`ζ'` of `𝒳'` over `ζ` has as local ring a discrete valuation ring (The Stacks Project,
Lemma 10.119.7, Tag 00PD), the valuation ring of `w` on the function field of `X_{K'}`. As `τ_F`
fixes `w`, `T` fixes `ζ'`, and it acts on `κ(ζ') ⊆ κ(w)` as `τ_F` does, trivially. So `ν α` and
`ν` agree at the generic point of `C`, hence on a dense open subset of the reduced curve `C`,
`𝒳_κ` being of finite type over `κ`, hence everywhere, `𝒳_κ` being separated (Q. Liu, *Algebraic
Geometry and Arithmetic Curves*, Oxford, 2002, §3.3, Proposition 3.11).

This needs further decomposition. -/
theorem NormalModel.comp_eq_of_reducesTo [IsDiscreteValuationRing O]
    [IsAlgClosed (ResidueField O)] (𝒳 : X.NormalModel O) (ηX : SAV.spec K F ⟶ X.toOver)
    (hη : Flat ηX.left ∧ Mono ηX.left) (hF : IsCurveFunctionField K F) (v : ValuationSubring F)
    {C : SmoothProjCurve (ResidueField O)} (ν : C.toSFT ⟶ RelPic.specialFibre 𝒳.toSFT)
    (hνv : ∃ ζ, 𝒳.IsComponentValuation ηX v ζ ∧ ∃ y, (ν.hom ≫ pullback.fst _ _).base y = ζ)
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] (W : ValuationSubring Ω)
    {FΩ : Type} [Field FΩ] [Algebra Ω FΩ] [Algebra F FΩ] [Algebra K FΩ] [IsScalarTower K Ω FΩ]
    [IsScalarTower K F FΩ] (hFΩ : IsCurveFunctionField Ω FΩ)
    (hgen : IntermediateField.adjoin Ω (Set.range (algebraMap F FΩ)) = ⊤)
    (ηΩ : SAV.spec Ω FΩ ⟶ X.baseChange Ω) (hηΩ : Flat ηΩ.left ∧ Mono ηΩ.left)
    (hηΩη : ηΩ.left ≫ pullback.fst _ _ =
      Spec.map (CommRingCat.ofHom (algebraMap F FΩ)) ≫ ηX.left)
    (w : ValuationSubring FΩ) (hwv : w.comap (algebraMap F FΩ) = v)
    (hwW : w.comap (algebraMap Ω FΩ) = W) (τ : Aut (X.baseChange Ω)) (τF : FΩ ≃ₐ[Ω] FΩ)
    (hτ : ηΩ ≫ τ.hom = SAV.specMap τF.toAlgHom ≫ ηΩ) (hfix : w.comap (τF : FΩ →+* FΩ) = w)
    (htriv : ∀ x ∈ w, w.valuation (τF x - x) < 1)
    {α : RelPic.specialFibre 𝒳.toSFT ⟶ RelPic.specialFibre 𝒳.toSFT}
    (hα : 𝒳.ReducesTo W τ α) : ν ≫ α = ν := by
  sorry

/-- (Step 5 of #2313, the last step of the outline of `NormalModel.action_specialFibre`.)
**`A = Σ_s a_s`.** Let `θ : 𝒜 ≅ 𝒥` and `e : 𝒥 ×_O κ ≅ D` be comparisons as in
`NormalModel.exists_comparisons`: `θ` is equivariant (`NormalModel.IsAutEquivariant`) and `e`
carries `P₀` to the base change of `P`, normalized along `x`. Let `τ_s` (`s ∈ M`) be automorphisms
of `X_Ω` reducing to automorphisms `α_s` of `𝒳_κ` (`NormalModel.ReducesTo`), and `a_s` the
endomorphism of `D` classifying the pullback of `P₀` along `α_s⁻¹`, normalized along `x`. Let `ν`
be an endomorphism of `J` with `ν_Ω = Σ_s τ_{s,*}`, `Ν` its extension to `𝒜`, and `A` the
endomorphism of `D` given by `Ν` through `θ` and `e`. Then `A = Σ_s a_s`.

Proof outline. Let `K'` be a finite extension of `K` in `Ω` over which all `τ_s` extend, to `T_s`
on `𝒳 ⊗ O'` with `O' = W ∩ K'` (if `M` is finite; otherwise both sides vanish, as each `τ_{s,*}`
and each `a_s` is an automorphism of a non-zero group scheme). By the universal property of `P`,
the pullback of `P` along `T_s⁻¹`, normalized along `s`, is classified by an endomorphism `b_s` of
`𝒥_{O'}`. On the generic fibre `b_s` is `θ τ_{s,*} θ⁻¹` (equivariance of `θ`), and on the special
fibre it is `e⁻¹ a_s e` (the property of `e` and the uniqueness of classifying maps). On an
`O'`-point of `𝒥`, `θ Ν θ⁻¹` and `Σ_s b_s` agree on the generic fibre, hence agree, `𝒥 ≅ 𝒜` being
separated (S. Bosch, W. Lütkebohmert, M. Raynaud, *Néron Models*, Springer, 1990, §1.2,
Definition 1 and Proposition 8). Every `κ`-point of `D` lifts to an `O'`-point of `𝒥`, which is
smooth over the henselian ring `O'` (*loc. cit.*, §2.3, Proposition 5), and `D` is reduced, so
`e⁻¹ A e = Σ_s e⁻¹ a_s e` (Q. Liu, *Algebraic Geometry and Arithmetic Curves*, Oxford, 2002,
§3.3, Proposition 3.11).

This needs further decomposition. -/
theorem NormalModel.eq_finsum_of_reducesTo [IsDiscreteValuationRing O] [HenselianLocalRing O]
    [IsAlgClosed (ResidueField O)] (𝒳 : X.NormalModel O) (𝒥X : X.AbelJacobiSystem)
    (ηX : SAV.spec K F ⟶ X.toOver) (hη : Flat ηX.left ∧ Mono ηX.left)
    (hF : IsCurveFunctionField K F) (hg : 2 ≤ TauCeti.genus K F) {s : SFT.base _ ⟶ 𝒳.toSFT}
    {𝒥 : AGp (Spec (.of O))} {P : RelPic.Lines 𝒳.toSFT (RelPic.over 𝒥.alg)}
    (r : RelPic.RepresentsZero 𝒳.toSFT s 𝒥 P) (𝒜 : (ofTC 𝒥X.J).GoodModel O)
    {x : PicCore.star (ResidueField O) ⟶ RelPic.specialFibre 𝒳.toSFT}
    {P₀ : PicCore.Lines (RelPic.specialFibre 𝒳.toSFT)
      (PicCore.over (𝒥.baseChange (Spec.map (CommRingCat.ofHom (residue O)))).alg)}
    (r₀ : PicCore.RepresentsZero (RelPic.specialFibre 𝒳.toSFT) x
      (𝒥.baseChange (Spec.map (CommRingCat.ofHom (residue O)))) P₀)
    (θ : 𝒜.sch ≅ 𝒥.over)
    (e : (Over.pullback (Spec.map (CommRingCat.ofHom (residue O)))).obj 𝒥.over ≅
      (𝒥.baseChange (Spec.map (CommRingCat.ofHom (residue O)))).over)
    (hθ : IsMonHom θ.hom) (he : IsMonHom e.hom) (hθτ : 𝒳.IsAutEquivariant 𝒥X s P θ)
    (heP : PicCore.specializeLine _ e.hom P₀ = PicCore.normalize x
      (RelPic.baseLine (𝒳.toSFT.cart (Spec.map (CommRingCat.ofHom (residue O))))
        (𝒥.cart (Spec.map (CommRingCat.ofHom (residue O)))).alg P))
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] (W : ValuationSubring Ω)
    {M : Type} (τ : M → Aut (X.baseChange Ω))
    (α : M → (RelPic.specialFibre 𝒳.toSFT ⟶ RelPic.specialFibre 𝒳.toSFT)) [∀ m, IsIso (α m)]
    (hα : ∀ m, 𝒳.ReducesTo W (τ m) (α m))
    (a : M → (𝒥.baseChange (Spec.map (CommRingCat.ofHom (residue O))) ⟶
      𝒥.baseChange (Spec.map (CommRingCat.ofHom (residue O)))))
    (ha : ∀ m, PicCore.specializeLine _ (PicCore.toOver (a m).alg) P₀ =
      PicCore.normalize x (PicCore.restrictLine (inv (α m)) P₀))
    (y₀ : X.Point Ω) (νE : AbelianVariety.End 𝒥X.J)
    (hνE : AbelianVariety.End.baseChange 𝒥X.J Ω νE = ∑ᶠ m, 𝒥X.autAction Ω y₀ (τ m))
    (Ν : 𝒜.sch ⟶ 𝒜.sch) (hΝ : 𝒜.IsExtension 𝒜 (AbelianVariety.End.toHom νE) Ν)
    (A : 𝒥.baseChange (Spec.map (CommRingCat.ofHom (residue O))) ⟶
      𝒥.baseChange (Spec.map (CommRingCat.ofHom (residue O))))
    (hA : A.asOver = e.inv ≫ (Over.pullback (Spec.map (CommRingCat.ofHom (residue O)))).map
      (θ.inv ≫ Ν ≫ θ.hom) ≫ e.hom) :
    A = ∑ᶠ m, a m := by
  sorry

end SectionConjecture.SmoothProjCurve
