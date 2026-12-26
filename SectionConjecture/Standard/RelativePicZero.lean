import SectionConjecture.AbelianVarieties.GoodReduction
import SectionConjecture.Standard.AbelRestriction
import SectionConjecture.Standard.AlbaneseBridge
import SectionConjecture.Standard.RelativePicFunctor
import OAI.NumberTheory.Transcendence.AGp.Albanese
import OAI.NumberTheory.Transcendence.MixedTate.AV.CoverageProper
import OAI.NumberTheory.Transcendence.PeriodRelations.Proper.Curve.Marking
import OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes.Lines
import OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes.Neutral
import OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes.Eval
import OAI.AlgebraicGeometry.FunctionFieldBSD.IntersectionTheory.Marked
import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.DescChar

/-!
# The relative `Pic⁰` of a curve over a discrete valuation ring

The inputs of `SmoothProjCurve.GoodModel.exists_relativeJacobian`
(`Standard/RelativeJacobian.lean`), stated with openai/math's Picard schemes over fields
(`OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes`), and the deduction of its fibre
statements from them.

* `JacobianExistence.abelFamily Y q`: for a curve `Y` over a field with a rational point `q`,
  the class of `L^q = O(Δ − {q} × Y − Y × {q})` on `Y × Y`. The map `Y → Pic⁰_Y` that it
  classifies is the Abel map `t ↦ [t − q]` (J. S. Milne, *Jacobian Varieties*, §2).
* `JacobianExistence.exists_picZero_abelianScheme` (standard result): a smooth proper curve with
  a section over a discrete valuation ring has a relative `Pic⁰`, an abelian scheme whose base
  change to every field represents the `Pic⁰` of the fibre, and an Abel map into it.
* `JacobianExistence.existsUnique_comp_eq_of_abelFamily`: the Abel map
  `t ↦ [t − q]` of a curve into its `Pic⁰` is an Albanese map (Milne, Proposition 6.1).
* `JacobianExistence.exists_isAlbanese_fibre`: hence every fibre of the relative `Pic⁰` is an
  abelian variety, and the Abel map translated by any rational point `x₀` is Albanese for `x₀`.
* `isAlbanese_translate`: an Albanese map for one base point gives one for every other base
  point, by translation.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
open OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.FunctionFieldBSD
open OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore (star Lines specializeLine normalize
  RepresentsZero)
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace SectionConjecture

section Translate

variable {K : Type} [Field K]

/-- **Changing the base point of an Albanese map.** If `a : X → J` is an Albanese map for
`(X, y)`, then for every rational point `x₀` of `X` the translate `x ↦ a(x) − a(x₀)` is an
Albanese map for `(X, x₀)`. -/
theorem isAlbanese_translate {X : Over (Spec (.of K))} {y : 𝟙_ (Over (Spec (.of K))) ⟶ X}
    {J : AbelianVariety K} {a : X ⟶ J.toOver} (h : AbelianVariety.IsAlbanese y a)
    (x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ X) :
    AbelianVariety.IsAlbanese x₀ (a / (toUnit X ≫ x₀ ≫ a)) := by
  have hx : x₀ ≫ toUnit X = 𝟙 _ := toUnit_unique _ _
  have hy : y ≫ toUnit X = 𝟙 _ := toUnit_unique _ _
  refine ⟨?_, fun A f hf ↦ ?_⟩
  · rw [GrpObj.comp_div, reassoc_of% hx, div_self', MonObj.one_eq_one]
  · have hf' : y ≫ (f / (toUnit X ≫ y ≫ f)) = η[A.toOver] := by
      rw [GrpObj.comp_div, reassoc_of% hy, div_self', MonObj.one_eq_one]
    obtain ⟨φ, hφ, huniq⟩ := h.existsUnique_fac A _ hf'
    refine ⟨φ, ?_, fun φ' h' ↦ huniq φ' ?_⟩
    · dsimp only at hφ ⊢
      rw [GrpObj.div_comp, Category.assoc, Category.assoc, hφ, GrpObj.comp_div x₀, hf,
        reassoc_of% hx, GrpObj.comp_div, ← Hom.one_def, one_div, div_inv_eq_mul,
        div_mul_cancel]
    · dsimp only at h' ⊢
      rw [GrpObj.div_comp, Category.assoc, Category.assoc] at h'
      have hyF : y ≫ a ≫ AbelianVariety.Hom.toOverHom φ' = η[A.toOver] := by
        rw [reassoc_of% h.comp_eq_one, IsMonHom.one_hom]
      have e1 := congrArg (y ≫ ·) h'
      rw [GrpObj.comp_div, hyF, reassoc_of% hy, MonObj.one_eq_one, one_div, inv_eq_iff_eq_inv]
        at e1
      rw [div_eq_iff_eq_mul] at h'
      rw [h', e1, GrpObj.comp_inv, div_eq_mul_inv]

end Translate

namespace JacobianExistence

section AbelFamily

variable {L : Type} [Field L]

open Classical in
/-- **The Abel family** of a smooth curve `Y` over a field `L` with a rational point `q`: the
class of `L^q = O(Δ − {q} × Y − Y × {q})` on `Y × Y`, the second factor being the parameter
(the divisorial correspondence `L^P` of J. S. Milne, *Jacobian Varieties*, in *Arithmetic
Geometry*, Springer 1986, §2). Its restriction to `Y × {t}` is `O(t − q)`, so the map
`Y → Pic⁰_Y` that it classifies is the Abel map `t ↦ [t − q]`.

Here `O(Δ)` is the line bundle with a regular section cutting out the diagonal, from
`Scheme.Hom.cut_diagonal`. Its class does not depend on that choice: the section identifies its
inverse with the ideal sheaf of the diagonal. Subtracting its pullback along `1 × q`, the class
of `{q} × Y`, and normalizing at `q` (`PicCore.normalize`), which removes `Y × {q}`, gives
`L^q`. `PicBaseChange.exists_abelFamily_cart` (`Standard/Jacobian.lean`) builds the same family.
When `Y` is not a smooth curve the value is `0`. -/
def abelFamily (Y : SchFT L) (q : star L ⟶ Y) : Lines Y (PicCore.over Y) :=
  if h : Smooth Y.π ∧ ∀ z, Y.π.rdim z = 1 then
    haveI := h.1
    let F : Lines Y (PicCore.over Y) := Scheme.pic _ (Y.π.cut_diagonal h.2).choose
    normalize q (F - specializeLine Y (PicCore.toOver (Y.toBase ≫ q)) F)
  else 0

/-- The Abel family is trivial on `Y × {q}`: the Abel map sends `q` to `0`. -/
theorem specializeLine_abelFamily (Y : SchFT L) (q : star L ⟶ Y) :
    specializeLine Y (PicCore.toOver q) (abelFamily Y q) = 0 := by
  unfold abelFamily
  split_ifs with h
  · rw [PicCore.specialize_normalize, map_sub, PicCore.specializeLine_specializeLine]
    have : PicCore.toOver q ≫ PicCore.toOver (Y.toBase ≫ q) = PicCore.toOver q := by
      apply Over.OverMorphism.ext
      change q.hom ≫ (Y.toBase ≫ q).hom = q.hom
      rw [← SFT.comp_hom, ← Category.assoc,
        show q ≫ Y.toBase = 𝟙 _ from Subsingleton.elim _ _, Category.id_comp]
    rw [this, sub_self, map_zero]
  · exact map_zero _

/-- A map `α : Y → D` that pulls the universal family `P` of `Pic⁰_Y` back to the Abel family
sends the base point `q` to `0`. -/
theorem comp_eq_zeroHom_of_abelFamily {Y : SchFT L} {q : star L ⟶ Y} {D : AGp (Sp L)}
    {P : Lines Y (PicCore.over D.alg)} (r : RepresentsZero Y q D P) {α : Y ⟶ D.alg}
    (hα : specializeLine Y (PicCore.toOver α) P = abelFamily Y q) : q ≫ α = D.zeroHom := by
  have h0 : specializeLine Y (PicCore.toOver D.zeroHom) P = 0 := by
    have h := map_zero (r.evaluate (PicCore.over (star L)))
    change specializeLine Y (PicCore.secOver D (PicCore.over (star L)) 0) P = 0 at h
    have e : PicCore.secOver D (PicCore.over (star L)) 0 = PicCore.toOver D.zeroHom :=
      Over.OverMorphism.ext
        (PeriodRelations.ModularPeriods.Sec.zero_sec_hom.trans (Category.id_comp _))
    rwa [e] at h
  have h1 : specializeLine Y (PicCore.toOver (q ≫ α)) P = 0 := by
    change specializeLine Y (PicCore.toOver q ≫ PicCore.toOver α) P = 0
    rw [← PicCore.specializeLine_specializeLine, hα, specializeLine_abelFamily]
  apply SFT.Hom.ext
  exact congrArg Over.Hom.left ((r.universal _
    (PicCore.Neutral.specialize r.neutral (PicCore.toOver D.zeroHom))
    (PicCore.Based.specialize (PicCore.toOver D.zeroHom) r.based)).unique (h1.trans h0.symm) rfl)

/-- **Standard result.** Let `Y` be a smooth proper geometrically connected curve over a field
`L` with a rational point `q`, let `D` with the family `P` represent `Pic⁰_Y` rigidified at `q`,
and let `α : Y → D` be the Abel map `t ↦ [t − q]`, the map that pulls `P` back to the Abel
family `abelFamily Y q`. Then every map `f : Y → A` to an abelian variety with `f(q) = 0` is
`ψ ∘ α` for a unique homomorphism `ψ : D → A`: the Abel map is an Albanese map for `(Y, q)`.

J. S. Milne, *Jacobian Varieties*, in *Arithmetic Geometry* (G. Cornell, J. H. Silverman,
eds.), Springer 1986, Proposition 6.1, p. 185, for positive genus; there `f^P` is the map with
`f^P(P) = 0` and `(1 × f^P)^* M^P ≅ L^P` (§2), which is `α`. In genus zero, `D` is a point and
`Y ≅ ℙ¹`, and every map from `ℙ¹` to an abelian variety is constant (J. S. Milne, *Abelian
Varieties* (v2.00, 2008), Proposition 3.9), so `f = 0` and `ψ = 0`.

The theta restriction formula (`exists_restrictLine_polarLine_of_diagonal`, Milne, §6,
Remark 6.10(b)) identifies the universal family with a pullback from `D × D`. Applying
`pointed_albanese_of_polar` then gives the universal property for `α`. -/
theorem existsUnique_comp_eq_of_abelFamily (Y : SchFT L) [Smooth Y.π] [IsProper Y.π]
    [GeometricallyConnected Y.π] (hd : ∀ z, Y.π.rdim z = 1) (q : star L ⟶ Y)
    {D : AGp (Sp L)} {P : Lines Y (PicCore.over D.alg)} (r : RepresentsZero Y q D P)
    (α : Y ⟶ D.alg) (hα : specializeLine Y (PicCore.toOver α) P = abelFamily Y q) :
    ∀ A : AGp (Sp L), A.AbVar → ∀ f : Y ⟶ A.alg, q ≫ f = A.zeroHom →
      ∃! ψ : D ⟶ A, α ≫ ψ.alg = f := by
  -- Compare with the projective, geometrically connected representative of Pic⁰.
  have : ConnectedSpace (Y.π.fiber (IsLocalRing.closedPoint L)) :=
    GeometricallyConnected.geometrically_connectedSpace _ _ _ (.of_hasPullback _ _)
  have : SmoothOfRelativeDimension 1 Y.π :=
    Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mpr ⟨inferInstance, hd⟩
  have : IsProjective Y.π := PeriodRelations.Proper.Curve.projective Y.π q.hom q.over
  obtain ⟨D₀, P₀, hproj, hconn, r₀⟩ := PicCore.Picard.exists_rep Y q
  obtain ⟨e, -⟩ := r.exists_iso r₀
  have : IsProper D.alg.π :=
    MorphismProperty.of_isPullback (P := @IsProper) (AGp.Cart.ofIso e).alg.pb hproj.isProper
  have : GeometricallyConnected D.alg.π :=
    MorphismProperty.of_isPullback (P := @GeometricallyConnected) (AGp.Cart.ofIso e).alg.pb hconn
  -- Apply the theta restriction formula to the section used in the Abel family.
  have h : Smooth Y.π ∧ ∀ z, Y.π.rdim z = 1 := ⟨inferInstance, hd⟩
  obtain ⟨s, hs, -, hΔ⟩ := (Y.π.cut_diagonal hd).choose_spec
  have h0 := comp_eq_zeroHom_of_abelFamily r hα
  unfold abelFamily at hα
  rw [dite_eq_left h] at hα
  obtain ⟨M, hM⟩ := exists_restrictLine_polarLine_of_diagonal Y hd q r α _ s hs hΔ hα
  exact pointed_albanese_of_polar r h0 M hM

/-- The Abel map `t ↦ [t − q]` of a curve into its `Pic⁰`, when `Pic⁰` is an abelian variety,
is an Albanese map for `(Y, q)` in openai/math's sense `AGp.IsAlbanese`. -/
theorem isAlbanese_of_abelFamily (Y : SchFT L) [Smooth Y.π] [IsProper Y.π]
    [GeometricallyConnected Y.π] (hd : ∀ z, Y.π.rdim z = 1) {q : star L ⟶ Y}
    {D : AGp (Sp L)} (hD : D.AbVar) {P : Lines Y (PicCore.over D.alg)}
    (r : RepresentsZero Y q D P) {α : Y ⟶ D.alg}
    (hα : specializeLine Y (PicCore.toOver α) P = abelFamily Y q) :
    AGp.IsAlbanese q D α where
  av := hD
  pointed := comp_eq_zeroHom_of_abelFamily r hα
  factor hA f hf := existsUnique_comp_eq_of_abelFamily Y hd q r α hα _ hA f hf

end AbelFamily

section Bridge

variable {L : Type} [Field L]

open LogBound.Vertical in
/-- openai/math's pointed universal property `AGp.IsAlbanese` of a map into an abelian variety
`D` gives TauCeti's `AbelianVariety.IsAlbanese` for the same map into `asTC`, as
`isAlbanese_of_pointed` does for base changes of curves. -/
theorem isAlbanese_asTC {Y : SchFT L} {q : star L ⟶ Y} {D : AGp (Sp L)} {α : Y ⟶ D.alg}
    (h : AGp.IsAlbanese q D α) :
    AbelianVariety.IsAlbanese (J := asTC h.av)
      (Over.homMk q.hom q.over : 𝟙_ (Over (Spec (.of L))) ⟶ PicCore.over Y)
      (PicCore.toOver α) := by
  refine ⟨?_, fun A f hf ↦ ?_⟩
  · apply Over.OverMorphism.ext
    change q.hom ≫ α.hom = D.zeroHom.hom
    exact congrArg SFT.Hom.hom h.pointed
  · have hzero : η[A.toOver].left = (model (ofTC A)).zeroHom.hom :=
      (congrArg (fun t : GrpObj A.toOver ↦ t.toMonObj.one.left) (model_group A)).symm
    let f' : Y ⟶ (model (ofTC A)).alg := ⟨f.left, Over.w f⟩
    have hf' : q ≫ f' = (model (ofTC A)).zeroHom := by
      apply SFT.Hom.ext
      exact (congrArg Over.Hom.left hf).trans hzero
    obtain ⟨ψ, hψ, huniq⟩ := h.factor (model_abVar _) f' hf'
    have hmon : @IsMonHom _ _ _ D.over A.toOver D.overGrp.toMonObj
        (model (ofTC A)).overGrp.toMonObj ψ.asOver := inferInstanceAs (IsMonHom ψ.asOver)
    rw [model_group A] at hmon
    let g : (asTC h.av).toOver ⟶ A.toOver := ψ.asOver
    have hg : IsMonHom g := hmon
    refine ⟨AbelianVariety.Hom.mk' g (IsMonHom.one_hom g) (IsMonHom.mul_hom g), ?_,
      fun Ψ' h' ↦ ?_⟩
    · apply Over.OverMorphism.ext
      rw [AbelianVariety.Hom.toOverHom_mk' g (IsMonHom.one_hom g) (IsMonHom.mul_hom g)]
      exact congrArg SFT.Hom.hom hψ
    · have hmon' : @IsMonHom _ _ _ D.over A.toOver D.overGrp.toMonObj
          (model (ofTC A)).overGrp.toMonObj (AbelianVariety.Hom.toOverHom Ψ') := by
        rw [model_group A]
        change IsMonHom (AbelianVariety.Hom.toOverHom Ψ')
        infer_instance
      obtain ⟨ψ', hψ'⟩ := @AGp.exists_asOver _ D (model (ofTC A)) _ hmon'
      have hαψ' : α ≫ ψ'.alg = f' := by
        apply SFT.Hom.ext
        change α.hom ≫ ψ'.asOver.left = f.left
        rw [hψ']
        exact congrArg Over.Hom.left h'
      apply AbelianVariety.Hom.toOverHom_injective
      rw [← hψ', huniq ψ' hαψ',
        AbelianVariety.Hom.toOverHom_mk' g (IsMonHom.one_hom g) (IsMonHom.mul_hom g)]

end Bridge

section Relative

/-- The base change `s_S : S → A_S` of a section `s` of `A → T` along `u : S → T`. -/
abbrev sectionBaseChange {S T : Scheme.{0}} {A : SFT T} (s : SFT.base T ⟶ A) (u : S ⟶ T) :
    SFT.base S ⟶ A.baseChange u :=
  ⟨pullback.lift (u ≫ s.hom) (𝟙 S) (by
    rw [Category.assoc, s.over]; exact (Category.comp_id u).trans (Category.id_comp u).symm),
    pullback.lift_snd _ _ _⟩

/-- `exists_picZero_abelianScheme` from a relative `Pic⁰` of `𝒳` that is an abelian scheme
(`h𝒥`), as `RelPic.exists_representsZero_abelianScheme` gives over any discrete valuation ring.
`SmoothProjCurve.GoodModel.exists_relativeJacobian_of_henselian` uses it with the relative `Pic⁰`
built from the special fibre over a strictly henselian base
(`SmoothProjCurve.GoodModel.exists_representsZero_of_henselian`). -/
theorem exists_picZero_abelianScheme_of {R : Type} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] (𝒳 : SFT (Spec (.of R))) [Smooth 𝒳.π] [IsProper 𝒳.π]
    [GeometricallyConnected 𝒳.π] (hd : ∀ z, 𝒳.π.rdim z = 1) (s : SFT.base _ ⟶ 𝒳)
    (h𝒥 : ∃ (𝒥 : AGp (Spec (.of R))) (P : RelPic.Lines 𝒳 (RelPic.over 𝒥.alg)),
      RelPic.RepresentsZero 𝒳 s 𝒥 P ∧ IsProper 𝒥.alg.π ∧ Smooth 𝒥.alg.π ∧
        GeometricallyConnected 𝒥.alg.π) :
    ∃ (𝒥 : AGp (Spec (.of R))) (a : 𝒳 ⟶ 𝒥.alg), IsProper 𝒥.alg.π ∧ Smooth 𝒥.alg.π ∧
      GeometricallyConnected 𝒥.alg.π ∧ ∀ (L : Type) [Field L] (φ : R →+* L),
        ∃ P : Lines (𝒳.baseChange (Spec.map (CommRingCat.ofHom φ)))
            (PicCore.over (𝒥.baseChange (Spec.map (CommRingCat.ofHom φ))).alg),
          RepresentsZero (𝒳.baseChange (Spec.map (CommRingCat.ofHom φ)))
            (sectionBaseChange s _) (𝒥.baseChange (Spec.map (CommRingCat.ofHom φ))) P ∧
          specializeLine _ (PicCore.toOver (a.baseChange (Spec.map (CommRingCat.ofHom φ)))) P =
            abelFamily _ (sectionBaseChange s _) := by
  obtain ⟨𝒥, P, r, hp, hsm, hgc⟩ := h𝒥
  obtain ⟨a, ha⟩ := RelPic.exists_abelMap s hd r
  refine ⟨𝒥, a, hp, hsm, hgc, fun L _ φ ↦ ?_⟩
  set u := Spec.map (CommRingCat.ofHom φ)
  have hy : (sectionBaseChange s u).hom ≫ (𝒳.cart u).hom = u ≫ s.hom := pullback.lift_fst _ _ _
  have : Smooth (𝒳.baseChange u).π := inferInstanceAs (Smooth (pullback.snd 𝒳.π u))
  have hdY : ∀ z, (𝒳.baseChange u).π.rdim z = 1 := fun z ↦
    (Scheme.Hom.rdim_baseChange (IsPullback.of_hasPullback 𝒳.π u) z).trans (hd _)
  refine ⟨RelPic.baseLine (𝒳.cart u) (𝒥.cart u).alg P,
    r.baseChange s (𝒳.cart u) (𝒥.cart u) hy, ?_⟩
  rw [RelPic.specialize_baseLine_toOver (𝒳.cart u) (𝒥.cart u).alg (SFT.comm_baseChange a u),
    ha, abelFamily]
  split_ifs with h
  · obtain ⟨hM, hσ, hΔ⟩ := ((𝒳.baseChange u).π.cut_diagonal hdY).choose_spec.choose_spec
    exact RelPic.baseLine_abelFamily s hd (𝒳.cart u) hy hM hσ hΔ
  · exact absurd ⟨this, hdY⟩ h

/-- **Standard result.** Let `𝒳` be a smooth proper curve with geometrically connected fibres
over a discrete valuation ring `R`, with a section `s`. Its relative `Pic⁰` is an abelian scheme
`𝒥` over `R` (a commutative group scheme, proper and smooth with geometrically connected
fibres) that commutes with base change: for every field `L` and ring map `φ : R → L`, the base
change `𝒥_L` with a family `P` represents the `Pic⁰` of the fibre `𝒳_L` rigidified along `s_L`
(`PicCore.RepresentsZero`). The Abel map `a : 𝒳 → 𝒥` is the point of `𝒥` over `𝒳` given by
`O(Δ − s × 𝒳 − 𝒳 × s)` on `𝒳 ×_R 𝒳`. The diagonal and this class commute with base change, so
`a_L` pulls `P` back to the Abel family `abelFamily 𝒳_L s_L` of the fibre.

S. Bosch, W. Lütkebohmert, M. Raynaud, *Néron Models*, Springer 1990, §9.3 and §9.4,
Proposition 4; J. S. Milne, *Jacobian Varieties*, in *Arithmetic Geometry* (G. Cornell,
J. H. Silverman, eds.), Springer 1986, Theorem 8.1, p. 192, and the discussion following it,
p. 193: for a projective flat family of integral curves, `Pic⁰` is represented when there is a
section, commutes with base change, and is an abelian scheme when the family is smooth. `𝒳` is
projective over `R`, being a regular proper curve over a Dedekind scheme (Q. Liu, *Algebraic
Geometry and Arithmetic Curves*, Oxford 2002, §8.3).

`JacobianExistence.exists_good_picZero` (`Standard/RelativePicard.lean`) comes from the same
source, for a curve without a section and without the Abel map; neither statement implies the
other. Searched Mathlib, TauCeti, openai/math and this repository. openai/math represents `Pic⁰`
only over fields (`PicCore.Picard.exists_rep`); its relative fppf Picard sheaf
(`AbelianModuli.HilbertConstruction.Picard.PicardSheaf`) comes with no representing scheme.
This needs further decomposition. -/
theorem exists_picZero_abelianScheme {R : Type} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] (𝒳 : SFT (Spec (.of R))) [Smooth 𝒳.π] [IsProper 𝒳.π]
    [GeometricallyConnected 𝒳.π] (hd : ∀ z, 𝒳.π.rdim z = 1) (s : SFT.base _ ⟶ 𝒳) :
    ∃ (𝒥 : AGp (Spec (.of R))) (a : 𝒳 ⟶ 𝒥.alg), IsProper 𝒥.alg.π ∧ Smooth 𝒥.alg.π ∧
      GeometricallyConnected 𝒥.alg.π ∧ ∀ (L : Type) [Field L] (φ : R →+* L),
        ∃ P : Lines (𝒳.baseChange (Spec.map (CommRingCat.ofHom φ)))
            (PicCore.over (𝒥.baseChange (Spec.map (CommRingCat.ofHom φ))).alg),
          RepresentsZero (𝒳.baseChange (Spec.map (CommRingCat.ofHom φ)))
            (sectionBaseChange s _) (𝒥.baseChange (Spec.map (CommRingCat.ofHom φ))) P ∧
          specializeLine _ (PicCore.toOver (a.baseChange (Spec.map (CommRingCat.ofHom φ)))) P =
            abelFamily _ (sectionBaseChange s _) :=
  exists_picZero_abelianScheme_of 𝒳 hd s (RelPic.exists_representsZero_abelianScheme 𝒳 hd s)

variable {R : Type} [CommRing R] {L : Type} [Field L]

/-- **The fibres of the relative `Pic⁰`.** Given the conclusion of
`exists_picZero_abelianScheme` over a field `L` with `φ : R → L`, the fibre of `𝒥` over `L` is an
abelian variety, and for every rational point `x₀` of the fibre of `𝒳`, the translate
`x ↦ a(x) − a(x₀)` of the Abel map is an Albanese map for the fibre based at `x₀`. -/
theorem exists_isAlbanese_fibre (𝒳 : SFT (Spec (.of R))) [Smooth 𝒳.π] [IsProper 𝒳.π]
    [GeometricallyConnected 𝒳.π] (hd : ∀ z, 𝒳.π.rdim z = 1) (s : SFT.base _ ⟶ 𝒳)
    (𝒥 : AGp (Spec (.of R))) [IsProper 𝒥.alg.π] [Smooth 𝒥.alg.π]
    [GeometricallyConnected 𝒥.alg.π] (a : 𝒳 ⟶ 𝒥.alg) (φ : R →+* L)
    (H : ∃ P : Lines (𝒳.baseChange (Spec.map (CommRingCat.ofHom φ)))
            (PicCore.over (𝒥.baseChange (Spec.map (CommRingCat.ofHom φ))).alg),
          RepresentsZero (𝒳.baseChange (Spec.map (CommRingCat.ofHom φ)))
            (sectionBaseChange s _) (𝒥.baseChange (Spec.map (CommRingCat.ofHom φ))) P ∧
          specializeLine _ (PicCore.toOver (a.baseChange (Spec.map (CommRingCat.ofHom φ)))) P =
            abelFamily _ (sectionBaseChange s _)) :
    ∃ (J : AbelianVariety L)
      (i : (Over.pullback (Spec.map (CommRingCat.ofHom φ))).obj 𝒥.over ≅ J.toOver),
      ∀ x₀ : 𝟙_ _ ⟶ (Over.pullback (Spec.map (CommRingCat.ofHom φ))).obj (Over.mk 𝒳.π),
        AbelianVariety.IsAlbanese x₀
          (((Over.pullback (Spec.map (CommRingCat.ofHom φ))).map
              (Over.homMk a.hom a.over : Over.mk 𝒳.π ⟶ 𝒥.over) ≫ i.hom) /
            (toUnit _ ≫ x₀ ≫ (Over.pullback (Spec.map (CommRingCat.ofHom φ))).map
              (Over.homMk a.hom a.over : Over.mk 𝒳.π ⟶ 𝒥.over) ≫ i.hom)) := by
  obtain ⟨P, r, hP⟩ := H
  set u := Spec.map (CommRingCat.ofHom φ) with hu
  let Y := 𝒳.baseChange u
  let D := 𝒥.baseChange u
  have : Smooth Y.π := inferInstanceAs (Smooth (pullback.snd 𝒳.π u))
  have : IsProper Y.π := inferInstanceAs (IsProper (pullback.snd 𝒳.π u))
  have : GeometricallyConnected Y.π :=
    inferInstanceAs (GeometricallyConnected (pullback.snd 𝒳.π u))
  have hdY : ∀ z, Y.π.rdim z = 1 := fun z ↦
    (Scheme.Hom.rdim_baseChange (IsPullback.of_hasPullback 𝒳.π u) z).trans (hd _)
  have : Smooth D.alg.π := inferInstanceAs (Smooth (pullback.snd 𝒥.alg.π u))
  have : IsProper D.alg.π := inferInstanceAs (IsProper (pullback.snd 𝒥.alg.π u))
  have : GeometricallyConnected D.alg.π :=
    inferInstanceAs (GeometricallyConnected (pullback.snd 𝒥.alg.π u))
  have hD : D.AbVar := D.abVar_iff_of_field.mpr ⟨inferInstance,
    AGp.Good.geomIntegral ⟨inferInstance, inferInstance⟩⟩
  have tc := isAlbanese_asTC (isAlbanese_of_abelFamily Y hdY hD r hP)
  refine ⟨asTC hD, Iso.refl _, fun x₀ ↦ ?_⟩
  have e : (Over.pullback u).map (Over.homMk a.hom a.over : Over.mk 𝒳.π ⟶ 𝒥.over) =
      PicCore.toOver (a.baseChange u) := by
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · exact (pullback.lift_fst _ _ _).trans (SFT.baseChange_cart a u).symm
    · exact (pullback.lift_snd _ _ _).trans ((SFT.Hom.baseChange a u).over).symm
  simp only [Iso.refl_hom]
  rw [e]
  exact isAlbanese_translate tc x₀

end Relative

end JacobianExistence

namespace SmoothProjCurve.GoodModel

variable {k : Type} [Field k] {O : ValuationSubring k} {X : SmoothProjCurve k}

/-- A good model of a curve has relative dimension one at every point: the relative dimension
of a smooth morphism is locally constant, the model is connected, and on the generic fibre it is
the dimension of the curve. -/
theorem rdim_eq_one (𝒳 : X.GoodModel O) (z : 𝒳.sch.left) : 𝒳.sch.hom.rdim z = 1 := by
  let j := Spec.map (CommRingCat.ofHom (algebraMap O k))
  have : ConnectedSpace 𝒳.sch.left :=
    GeometricallyConnected.connectedSpace 𝒳.sch.hom 𝒳.sch.hom.isOpenMap
  have : ConnectedSpace (pullback 𝒳.sch.hom j : Scheme) :=
    GeometricallyConnected.connectedSpace_of_subsingleton (f := pullback.snd 𝒳.sch.hom j)
  obtain ⟨w⟩ : Nonempty (pullback 𝒳.sch.hom j : Scheme) := inferInstance
  have h := (pullback.snd 𝒳.sch.hom j).rdim_eq_dim w
  have h₁ : topologicalKrullDim (pullback 𝒳.sch.hom j : Scheme) = 1 := by
    rw [← X.dim_eq_one]
    exact IsHomeomorph.topologicalKrullDim_eq _
      ((Over.forget _).mapIso 𝒳.generic).hom.homeomorph.isHomeomorph
  rw [Scheme.Hom.rdim_baseChange (IsPullback.of_hasPullback 𝒳.sch.hom j),
    𝒳.sch.hom.isLocallyConstant_rdim.apply_eq_of_preconnectedSpace _ z, h₁] at h
  exact_mod_cast h

/-- A rational point of the curve extends to a section of its good model, by the valuative
criterion of properness. -/
theorem exists_section (𝒳 : X.GoodModel O) (x : 𝟙_ (Over (Spec (.of k))) ⟶ X.toOver) :
    ∃ l : Spec (.of O) ⟶ 𝒳.sch.left, l ≫ 𝒳.sch.hom = 𝟙 _ := by
  have hp : ValuativeCriterion 𝒳.sch.hom := by
    have h : IsProper 𝒳.sch.hom := inferInstance
    rw [IsProper.eq_valuativeCriterion] at h
    exact h.1.1.1
  let xg := x ≫ 𝒳.generic.inv
  have hxg : xg.left ≫ pullback.snd 𝒳.sch.hom
      (Spec.map (CommRingCat.ofHom (algebraMap O k))) = 𝟙 _ := Over.w xg
  let sq : ValuativeCommSq 𝒳.sch.hom :=
    { R := O
      K := k
      i₁ := xg.left ≫ pullback.fst _ _
      i₂ := 𝟙 _
      commSq := ⟨by rw [Category.assoc, pullback.condition, reassoc_of% hxg,
        Category.comp_id]⟩ }
  obtain ⟨u⟩ := hp sq
  exact ⟨u.default.l, u.default.fac_right⟩

end SmoothProjCurve.GoodModel

end SectionConjecture
