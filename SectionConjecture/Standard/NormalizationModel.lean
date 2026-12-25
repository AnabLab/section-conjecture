import OAI.AlgebraicGeometry.AbelianScheme.HomExtensionLocalRings
import SectionConjecture.Foundations.CurveNormalModel
import SectionConjecture.Standard.NormalizationChart
import SectionConjecture.Standard.NormalizationFlat
import SectionConjecture.Standard.NormalizationLine

/-!
# The normalization of `ℙ¹_O` in a curve is a normal model

The proof of N1a.2 (#1977, `Standard/NormalModelRealize.lean`). Let `X` be a smooth projective curve
over `K` with generic point `η : Spec F → X`, `O ⊆ K` a discrete valuation ring, and `f ∈ F`
transcendental over `K`.

* `exists_curve_to_line`: `f` gives a finite morphism `h : X → ℙ¹_K`, with `ℙ¹_K` the generic fibre
  of `ℙ¹_O`. Let `q : X → ℙ¹_O` be the composite.
* `finite_and_isIntegrallyClosed_chart`: over the two standard charts of `ℙ¹_O`, the normalization
  of `ℙ¹_O` in `X` is the spectrum of a normal ring, finite over the functions of the chart.
* `exists_normalModel`: the normalization is a normal model of `X`, with the spectrum of the
  integral closure of `O[f]` in `F` as an open chart.

As `ℙ¹_O` is normalized in `X`, not in `Spec F`, the generic fibre is `X` itself
(`isPullback_toNormalization`), and the uniqueness of the curve with function field `F` is not
needed.
-/

noncomputable section

namespace SectionConjecture.Normalization

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

variable {K F : Type} [Field K] [Field F] [Algebra K F]

/-- A point `η : Spec F → Y` in an affine open `V` is given by the values of functions on `V`. -/
theorem specMap_evalAt_fromSpec {Y : Scheme.{0}} (η : Spec (.of F) ⟶ Y) {V : Y.Opens}
    (hV : IsAffineOpen V) (h : ⊤ ≤ η ⁻¹ᵁ V) :
    Spec.map (CommRingCat.ofHom (evalAt η V h)) ≫ hV.fromSpec = η := by
  have h1 := IsAffineOpen.SpecMap_appLE_fromSpec η hV (isAffineOpen_top _) h
  have h2 : CommRingCat.ofHom (evalAt η V h) = η.appLE V ⊤ h ≫ (Scheme.ΓSpecIso (.of F)).hom := rfl
  rw [h2, Spec.map_comp, Category.assoc, h1, IsAffineOpen.fromSpec_top,
    Scheme.isoSpec_Spec_inv, ← Category.assoc, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id,
    Category.id_comp]

variable (X : SmoothProjCurve K) (η : SAV.spec K F ⟶ X.toOver)

/-- `ℙ¹_O`. -/
abbrev Line (O : ValuationSubring K) : Scheme.{0} := Spec (.of O) ⨯ PSpace Bool

/-- `ℙ¹_O` over `Spec O`. -/
abbrev line (O : ValuationSubring K) : Line O ⟶ Spec (.of O) := prod.fst

/-- The standard charts of `ℙ¹_O`. -/
abbrev lineChart (O : ValuationSubring K) (i : Bool) : (Line O).Opens :=
  PSpace.relChart (Spec (.of O)) i

/-- `Spec K → Spec O`. -/
abbrev genericInclusion (O : ValuationSubring K) : Spec (.of K) ⟶ Spec (.of O) :=
  Spec.map (CommRingCat.ofHom (algebraMap O K))

variable (O : ValuationSubring K)

/-- A transcendental function `f` gives a finite morphism from `X` to `ℙ¹_K`, the generic fibre of
`ℙ¹_O`, whose coordinate has the value `f` at the generic point. -/
theorem exists_curve_to_line (hη : Flat η.left ∧ Mono η.left) (f : F) (hf : Transcendental K f) :
    ∃ h : X.toOver.left ⟶ pullback (line O) (genericInclusion O), IsFinite h ∧
      h ≫ pullback.snd _ _ = X.toOver.hom ∧
      (η.left ≫ h ≫ pullback.fst _ _) ≫ line O =
        Spec.map (CommRingCat.ofHom ((algebraMap K F).comp (algebraMap O K))) ∧
      ∃ h0 : ⊤ ≤ (η.left ≫ h ≫ pullback.fst _ _) ⁻¹ᵁ lineChart O false,
        evalAt (η.left ≫ h ≫ pullback.fst _ _) _ h0
          (PSpace.relRatio (Spec (.of O)) false true) = f := by
  obtain ⟨g, hg, h0, hf0⟩ := exists_point O f
  have : IsProper (line O) := IsProjective.isProper _
  let g' : Spec (.of F) ⟶ pullback (line O) (genericInclusion O) :=
    pullback.lift g (Spec.map (CommRingCat.ofHom (algebraMap K F))) (by
      rw [hg, ← Spec.map_comp, ← CommRingCat.ofHom_comp])
  obtain ⟨h, hh, hs⟩ := exists_hom_of_isProper X η hη (pullback.snd (line O) (genericInclusion O)) g'
    (pullback.lift_snd _ _ _)
  have hq : η.left ≫ h ≫ pullback.fst _ _ = g := by
    rw [← Category.assoc, hh]; exact pullback.lift_fst _ _ _
  have h1 : ⊤ ≤ ((η.left ≫ h) ≫ pullback.fst (line O) (genericInclusion O)) ⁻¹ᵁ
      lineChart O false := by
    rw [Category.assoc, hq]; exact h0
  refine ⟨h, ?_, hs, by rw [hq, hg], by simp only [hq]; exact ⟨h0, hf0⟩⟩
  refine isFinite_of_transcendental X η (pullback.snd (line O) (genericInclusion O)) h hs
    (pullback.fst (line O) (genericInclusion O) ⁻¹ᵁ lineChart O false) h1
    ((pullback.fst (line O) (genericInclusion O)).app _
      (PSpace.relRatio (Spec (.of O)) false true)) ?_
  rw [← evalAt_comp (η.left ≫ h) (pullback.fst (line O) (genericInclusion O)) _ h1]
  simp only [Category.assoc, hq, hf0]
  exact hf

variable {O}

section Chart

variable (hη : Flat η.left ∧ Mono η.left) (q : X.toOver.left ⟶ Line O)
  [IsAffineHom q]
  (hq : (η.left ≫ q) ≫ line O =
    Spec.map (CommRingCat.ofHom ((algebraMap K F).comp (algebraMap O K))))
  (i : Bool) (h : ⊤ ≤ (η.left ≫ q) ⁻¹ᵁ lineChart O i)

include η hη hq h in
/-- Over a standard chart of `ℙ¹_O`, the normalization of `ℙ¹_O` in `X` is finite and normal. -/
theorem finite_and_isIntegrallyClosed_chart [CharZero K] [IsDiscreteValuationRing O]
    (hF : TauCeti.IsFunctionField K F)
    (ht : Transcendental K (evalAt (η.left ≫ q) _ h (PSpace.relRatio (Spec (.of O)) i (!i)))) :
    letI := (q.app (lineChart O i)).hom.toAlgebra
    Module.Finite Γ(Line O, lineChart O i)
        (integralClosure Γ(Line O, lineChart O i)
          Γ(X.toOver.left, q ⁻¹ᵁ lineChart O i)) ∧
      IsIntegrallyClosed (integralClosure Γ(Line O, lineChart O i)
          Γ(X.toOver.left, q ⁻¹ᵁ lineChart O i)) := by
  let _ := (q.app (lineChart O i)).hom.toAlgebra
  let _ := (evalAt (η.left ≫ q) _ h).toAlgebra
  let _ := (evalAt η.left (q ⁻¹ᵁ lineChart O i) h).toAlgebra
  have : IsScalarTower Γ(Line O, lineChart O i)
      Γ(X.toOver.left, q ⁻¹ᵁ lineChart O i) F :=
    .of_algebraMap_eq (evalAt_comp η.left q _ h)
  have : Nonempty (q ⁻¹ᵁ lineChart O i) :=
    ⟨⟨η.left (IsLocalRing.closedPoint F), h (Set.mem_univ _)⟩⟩
  have : IsIntegrallyClosedIn Γ(X.toOver.left, q ⁻¹ᵁ lineChart O i) F :=
    isIntegrallyClosedIn_evalAt X η hη ((PSpace.isAffineOpen_relChart _ i).preimage q) h
  refine finite_and_isIntegrallyClosed (K := K) (F := F)
    (PSpace.relChartSpecEquiv (.of O) i) (evalAt_C hq i h) ?_ hF
  rw [PSpace.relChartSpecEquiv_X]
  exact ht

end Chart

/-- On an affine open `V = q⁻¹ U`, the map to the normalization is given by the inclusion of the
integral closure of `Γ(P, U)` in `Γ(Y, V)`; so a point of `Y` in `V` maps to the normalization
through the chart over `U`. -/
theorem comp_toNormalization {Y P : Scheme.{0}} (q : Y ⟶ P) [IsAffineHom q]
    (x : Spec (.of F) ⟶ Y) (U : P.affineOpens) (h : ⊤ ≤ x ⁻¹ᵁ q ⁻¹ᵁ U.1) :
    letI := (q.app U.1).hom.toAlgebra
    x ≫ q.toNormalization =
      Spec.map (CommRingCat.ofHom ((evalAt x (q ⁻¹ᵁ U.1) h).comp
        (integralClosure Γ(P, U.1) Γ(Y, q ⁻¹ᵁ U.1)).val.toRingHom)) ≫
        q.normalizationOpenCover.f U := by
  let _ := (q.app U.1).hom.toAlgebra
  have hV : IsAffineOpen (q ⁻¹ᵁ U.1) := U.2.preimage q
  have h1 : hV.fromSpec ≫ q.toNormalization =
      Spec.map (CommRingCat.ofHom
        (integralClosure Γ(P, U.1) Γ(Y, q ⁻¹ᵁ U.1)).val.toRingHom) ≫
        q.normalizationOpenCover.f U := by
    have h2 := q.ι_toNormalization U
    rw [← hV.toSpecΓ_fromSpec, Category.assoc] at h2
    rw [← cancel_epi hV.isoSpec.hom]
    exact h2
  refine (congrArg (· ≫ q.toNormalization) (specMap_evalAt_fromSpec x hV h)).symm.trans ?_
  refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h1)).trans ?_
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ q.normalizationOpenCover.f U) (Spec.map_comp _ _).symm)

/-- **The normalization of `ℙ¹_O` in `X` through `f` is a normal model of `X`**, with the spectrum
of the integral closure of `O[f]` in `F` as an open chart. -/
theorem exists_normalModel [Algebra O F] [IsScalarTower O K F] [CharZero K]
    [IsDiscreteValuationRing O] (hη : Flat η.left ∧ Mono η.left)
    (hF : TauCeti.IsFunctionField K F) (f : F) (hf : Transcendental K f) :
    ∃ (𝒳 : X.NormalModel O)
      (ι : Spec (.of (integralClosure (Algebra.adjoin O {f}) F)) ⟶ 𝒳.sch.left),
      IsOpenImmersion ι ∧
        Spec.map (CommRingCat.ofHom (algebraMap (integralClosure (Algebra.adjoin O {f}) F) F)) ≫
          ι = 𝒳.genericPoint η := by
  have : IsIntegral X.toOver.left := GeometricallyIntegral.isIntegral_of_subsingleton X.toOver.hom
  have : IsOpenImmersion (genericInclusion O) :=
    open OAI.AlgebraicGeometry.AbelianScheme in
    HomExtensionLocalRings.LocalRings.fraction_inclusion_isOpenImmersion
  obtain ⟨h, _, hs, hπ, h0, hf0⟩ := exists_curve_to_line X η O hη f hf
  let q : X.toOver.left ⟶ Line O := h ≫ pullback.fst (line O) (genericInclusion O)
  have : IsAffineHom (pullback.fst (line O) (genericInclusion O)) :=
    MorphismProperty.of_isPullback (P := @IsAffineHom.{0}) (IsPullback.of_hasPullback _ _).flip
      inferInstance
  have : IsAffineHom q :=
    inferInstanceAs (IsAffineHom (h ≫ pullback.fst (line O) (genericInclusion O)))
  have hf0' : f ≠ 0 := fun h => hf (h ▸ isAlgebraic_zero)
  obtain ⟨h1, hf1⟩ := exists_evalAt_inv hf0' h0 true hf0
  have hchart (i : Bool) : _ := show (letI := (q.app (lineChart O i)).hom.toAlgebra
      Module.Finite Γ(Line O, lineChart O i)
        (integralClosure Γ(Line O, lineChart O i) Γ(X.toOver.left, q ⁻¹ᵁ lineChart O i)) ∧
      IsIntegrallyClosed (integralClosure Γ(Line O, lineChart O i)
        Γ(X.toOver.left, q ⁻¹ᵁ lineChart O i))) from
    match i with
    | false => finite_and_isIntegrallyClosed_chart X η hη q hπ false h0 hF (by
        rw [Bool.not_false, hf0]; exact hf)
    | true => finite_and_isIntegrallyClosed_chart X η hη q hπ true h1 hF (by
        rw [Bool.not_true, hf1]
        exact fun h => hf (inv_inv f ▸ h.inv))
  have : IsFinite q.fromNormalization := isFinite_fromNormalization q fun x => by
    obtain ⟨i, hi⟩ := PSpace.exists_mem_relChart _ x
    exact ⟨_, hi, PSpace.isAffineOpen_relChart _ i, (hchart i).1⟩
  have : OAI.NumericalDimensionOne.StalkwiseNormal q.normalization :=
    stalkwiseNormal_normalization q fun x => by
      obtain ⟨i, hi⟩ := PSpace.exists_mem_relChart _ x
      exact ⟨_, hi, PSpace.isAffineOpen_relChart _ i, (hchart i).2⟩
  have : IsProjective (q.fromNormalization ≫ line O) := isProjective_comp_of_isFinite _ _
  have : IsProper (q.fromNormalization ≫ line O) := IsProjective.isProper _
  obtain ⟨_, _⟩ := hη
  have : Nonempty (SAV.spec K F).left := inferInstanceAs (Nonempty (Spec (.of F)))
  have : IsDominant η.left := Scheme.Hom.isDominant_of_flat η.left
  have : Flat (q.fromNormalization ≫ line O) :=
    flat_of_isDominant _ (η.left ≫ q.toNormalization)
      ((algebraMap K F).comp (algebraMap O K))
      ((algebraMap K F).injective.comp Subtype.val_injective) (by
        rw [← hπ, Category.assoc, Scheme.Hom.toNormalization_fromNormalization_assoc]
        simp only [q, Category.assoc])
  have hpb : IsPullback q.toNormalization X.toOver.hom (q.fromNormalization ≫ line O)
      (genericInclusion O) := hs ▸
    (isPullback_toNormalization h (pullback.fst (line O) (genericInclusion O))).paste_vert
      (IsPullback.of_hasPullback _ _)
  let 𝒳 : X.NormalModel O :=
    { sch := Over.mk (q.fromNormalization ≫ line O)
      flat := ‹_›
      projective := ‹_›
      proper := ‹_›
      integral := inferInstanceAs (IsIntegral q.normalization)
      normal := ‹_›
      generic := (Over.isoMk hpb.isoPullback hpb.isoPullback_hom_snd).symm }
  have hgen : 𝒳.genericPoint η = η.left ≫ q.toNormalization :=
    congrArg (η.left ≫ ·) hpb.isoPullback_hom_fst
  -- the chart over `Spec O[f]`
  let U : (Line O).affineOpens := ⟨lineChart O false, PSpace.isAffineOpen_relChart _ false⟩
  let _ := (q.app U.1).hom.toAlgebra
  let _ := (evalAt (η.left ≫ q) U.1 h0).toAlgebra
  let _ := (evalAt η.left (q ⁻¹ᵁ U.1) h0).toAlgebra
  have : IsScalarTower Γ(Line O, U.1) Γ(X.toOver.left, q ⁻¹ᵁ U.1) F :=
    .of_algebraMap_eq (evalAt_comp η.left q _ h0)
  have : Nonempty (q ⁻¹ᵁ U.1) := ⟨⟨η.left (IsLocalRing.closedPoint F), h0 (Set.mem_univ _)⟩⟩
  have : IsIntegrallyClosedIn Γ(X.toOver.left, q ⁻¹ᵁ U.1) F :=
    isIntegrallyClosedIn_evalAt X η ⟨‹_›, ‹_›⟩ (U.2.preimage q) h0
  have hr := range_algebraMap_integralClosure (K := K) (F := F)
    (B := Γ(X.toOver.left, q ⁻¹ᵁ U.1)) (PSpace.relChartSpecEquiv (.of O) false)
    (evalAt_C hπ false h0) f (by rw [PSpace.relChartSpecEquiv_X]; exact hf0)
  have hc : IsIntegralClosure (integralClosure Γ(Line O, U.1) Γ(X.toOver.left, q ⁻¹ᵁ U.1))
    Γ(Line O, U.1) F := isIntegralClosure_integralClosure
  obtain ⟨e, he⟩ := exists_ringEquiv_of_range_eq (C' := integralClosure (Algebra.adjoin O {f}) F)
    (algebraMap (integralClosure Γ(Line O, U.1) Γ(X.toOver.left, q ⁻¹ᵁ U.1)) F)
    (integralClosure (Algebra.adjoin O {f}) F).toSubring.subtype
    hc.algebraMap_injective Subtype.val_injective hr
  obtain ⟨c, hcι, hcη⟩ : ∃ c : Spec (.of (integralClosure Γ(Line O, U.1)
      Γ(X.toOver.left, q ⁻¹ᵁ U.1))) ⟶ q.normalization, IsOpenImmersion c ∧
      η.left ≫ q.toNormalization = Spec.map (CommRingCat.ofHom
        (algebraMap (integralClosure Γ(Line O, U.1) Γ(X.toOver.left, q ⁻¹ᵁ U.1)) F)) ≫ c :=
    ⟨q.normalizationOpenCover.f U,
      (fun i => inferInstance : ∀ i : q.normalizationOpenCover.I₀,
        IsOpenImmersion (q.normalizationOpenCover.f i)) U,
      comp_toNormalization q η.left U h0⟩
  have he' : e.toCommRingCatIso.hom ≫ CommRingCat.ofHom
      (algebraMap (integralClosure (Algebra.adjoin O {f}) F) F) = CommRingCat.ofHom
        (algebraMap (integralClosure Γ(Line O, U.1) Γ(X.toOver.left, q ⁻¹ᵁ U.1)) F) :=
    congrArg CommRingCat.ofHom he
  refine ⟨𝒳, Spec.map e.toCommRingCatIso.hom ≫ c,
    inferInstanceAs (IsOpenImmersion (Spec.map e.toCommRingCatIso.hom ≫ c)), ?_⟩
  rw [hgen, hcη, ← he', Spec.map_comp, Category.assoc]

end SectionConjecture.Normalization
