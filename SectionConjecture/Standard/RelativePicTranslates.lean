import SectionConjecture.Standard.RelativePicFunctor
import SectionConjecture.Standard.PicZeroTranslates
import SectionConjecture.Standard.HenselianSections

/-!
# Translates of an open chart cover the relative `Pic⁰`

Let `R` be a henselian discrete valuation ring with algebraically closed residue field, `𝒳` an
`R`-scheme with a section `s` whose special and generic fibre have a representable `Pic⁰`, and
`W` a smooth `R`-scheme, surjective onto `Spec R`, with an open chart `Q` of the rigidified
relative `Pic⁰` of `𝒳`. This file proves that finitely many translates `W + Q_w`, for `w ∈ W(R)`,
cover the relative `Pic⁰` (`RelPic.exists_finite_translates`).

* `RelPic.isChart_baseChange`: an open chart of the relative `Pic⁰` over `S` base changes to an
  open chart over every field `L → S`.
* `RelPic.exists_finite_translates_fibre`: over one geometric point `Spec Ω → S`, finitely many
  sections suffice if the base changes of the sections of `W` meet every non-empty open subset
  of `W_Ω` (from `PicZeroTranslates.IsChart.exists_finite_cover`). Whether `L_t - Q_w` comes from
  `W` can be tested on a point of `T ×_S Spec Ω` above `t`.
* The two geometric points of `Spec R` are the closed point, whose residue field is
  algebraically closed, and an algebraic closure of the fraction field. The density of the
  sections is `HenselianSections.exists_special` and `HenselianSections.exists_geometric`.

The fields of `RelPic.IsOpenChart` appear here as separate hypotheses, because that structure is
defined later, in the file that uses this one.
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.FunctionFieldBSD

namespace SectionConjecture.RelPic

section Fibre

variable {S : Scheme.{0}} {𝒳 : SFT S} {s : SFT.base S ⟶ 𝒳} {W : SFT S} {Q : Lines 𝒳 («over» W)}
  {L : Type} [Field L] {u : Sp L ⟶ S} {Y : SchFT L}

/-- The base change of the section `s` to a fibre `Y` of `𝒳`. -/
theorem exists_basePoint (c : SFT.Cart u Y 𝒳) (s : SFT.base S ⟶ 𝒳) :
    ∃ y : PicCore.star L ⟶ Y, y.hom ≫ c.hom = u ≫ s.hom :=
  ⟨⟨c.pb.lift (u ≫ s.hom) (𝟙 _) (by
    rw [Category.assoc, s.over, Category.id_comp]
    exact Category.comp_id _), c.pb.lift_snd _ _ _⟩, c.pb.lift_fst _ _ _⟩

variable (hn : Neutral 𝒳 Q) (hb : Based 𝒳 s Q)
  (hinj : ∀ {T : Over S} (g g' : T ⟶ «over» W),
    specializeLine 𝒳 g Q = specializeLine 𝒳 g' Q → g = g')
  (hloc : ∀ {T : Over S} (M : Lines 𝒳 T), Neutral 𝒳 M → Based 𝒳 s M →
    ∃ V : T.left.Opens, ∀ {T' : Over S} (f : T' ⟶ T),
      (∃ g : T' ⟶ «over» W, specializeLine 𝒳 g Q = specializeLine 𝒳 f M) ↔
        Set.range f.left ⊆ (V : Set T.left))

include hn hb hinj hloc

/-- **Base change of an open chart.** If `(W, Q)` is an open chart of the rigidified relative
`Pic⁰` of `𝒳` over `S`, its base change to a field `L → S` is an open chart of the rigidified
`Pic⁰` of the fibre. -/
theorem isChart_baseChange
    (c : SFT.Cart u Y 𝒳) {W' : SchFT L} (d : SFT.Cart u W' W) {y : PicCore.star L ⟶ Y}
    (hy : y.hom ≫ c.hom = u ≫ s.hom) :
    PicZeroTranslates.IsChart y W' (baseLine c d Q) where
  mem := ⟨(neutral_promote c _).mpr (Neutral.specialize _ hn _),
    (based_promote s c hy _).mpr (Based.specialize _ _ _ hb)⟩
  injective {T} g g' h := by
    rw [specialize_baseLine, specialize_baseLine] at h
    have e := congrArg CommaMorphism.left (hinj _ _ ((promote c T).injective h))
    ext : 1
    exact d.pb.hom_ext e ((Over.w g).trans (Over.w g').symm)
  locus {T} M hM := by
    obtain ⟨V, hV⟩ := hloc ((promote c T).symm M)
      ((neutral_promote c _).mp (by rw [AddEquiv.apply_symm_apply]; exact hM.1))
      ((based_promote s c hy _).mp (by rw [AddEquiv.apply_symm_apply]; exact hM.2))
    refine ⟨V, fun {T'} f ↦ Iff.trans ?_ (hV (downMap u f))⟩
    have hf : PicCore.specializeLine Y f M =
        promote c T' (specializeLine 𝒳 (downMap u f) ((promote c T).symm M)) := by
      rw [← specialize_promote, AddEquiv.apply_symm_apply]
    constructor
    · rintro ⟨g, hg⟩
      rw [specialize_baseLine, hf] at hg
      exact ⟨_, (promote c T').injective hg⟩
    · rintro ⟨g, hg⟩
      let g' : T' ⟶ PicCore.over W' :=
        Over.homMk (d.pb.lift g.left T'.hom (Over.w g)) (d.pb.lift_snd _ _ _)
      have hg' : downMap u g' ≫ cartParam d = g := by
        ext
        exact d.pb.lift_fst _ _ _
      exact ⟨g', by rw [specialize_baseLine, hg', hg, hf]⟩

/-- **Finitely many translates cover `Pic⁰` over one geometric point.** Let `(W, Q)` be an open
chart of the rigidified relative `Pic⁰` of `𝒳 → S`, and `Spec Ω → S` a geometric point such that
the `Pic⁰` of the fibre is represented, `W_Ω` is smooth and non-empty, and the base changes of the
sections `w ∈ W(S)` meet every non-empty open subset of `W_Ω`. Then there are finitely many
`w ∈ W(S)` such that for every neutral based family `M` on `𝒳 ×_S T` and every point `t ∈ T` over
the image of `Spec Ω`, there is a map `f : T' → T` with `t` in its image such that the pullback of
`M - Q_w` along `f` comes from `W`, for one of these `w`. -/
theorem exists_finite_translates_fibre [IsAlgClosed L] (c : SFT.Cart u Y 𝒳)
    {y₀ : PicCore.star L ⟶ Y} {D : AGp (Sp L)} {P : PicCore.Lines Y (PicCore.over D.alg)}
    (r₀ : PicCore.RepresentsZero Y y₀ D P) [Smooth W.π] [Surjective W.π]
    (hd : AlgebraicGeometry.IsIntegral (W.baseChange u).X →
      ∀ O : (W.baseChange u).X.Opens, (O : Set (W.baseChange u).X).Nonempty →
        ∃ (w : SFT.base S ⟶ W) (b : PicCore.star L ⟶ W.baseChange u),
          b.hom ≫ (W.cart u).hom = u ≫ w.hom ∧
            Set.range b.hom ⊆ (O : Set (W.baseChange u).X)) :
    ∃ F : Set (SFT.base S ⟶ W), F.Finite ∧ ∀ {T : Over S} (M : Lines 𝒳 T), Neutral 𝒳 M →
      Based 𝒳 s M → ∀ t : T.left, T.hom t ∈ Set.range u → ∃ w ∈ F, ∃ (T' : Over S) (f : T' ⟶ T)
        (g : T' ⟶ «over» W), t ∈ Set.range f.left ∧ specializeLine 𝒳 g Q = specializeLine 𝒳 f
          (M - specializeLine 𝒳 (Over.homMk T.hom (by simp) : T ⟶ «over» (SFT.base S))
            (specializeLine 𝒳 (toOver w) Q)) := by
  let d := W.cart u
  obtain ⟨y, hy⟩ := exists_basePoint c s
  have hc := isChart_baseChange hn hb hinj hloc c d hy
  have r := r₀.rebase y
  have : Smooth (W.baseChange u).π := MorphismProperty.of_isPullback d.pb inferInstance
  have : Nonempty (W.baseChange u).X := by
    have : Surjective (W.baseChange u).π := MorphismProperty.of_isPullback d.pb inferInstance
    exact ((W.baseChange u).π.surjective (⊥ : PrimeSpectrum L)).nonempty
  obtain ⟨F, hF, hFA, hcov⟩ := hc.exists_finite_cover r
    (A := {b | ∃ w : SFT.base S ⟶ W, b.hom ≫ d.hom = u ≫ w.hom}) (fun O hO ↦ by
      obtain ⟨w, b, hb, hbO⟩ := hd (hc.isIntegral_chart r) O hO
      exact ⟨b, ⟨w, hb⟩, hbO⟩)
  have : Finite F := hF
  choose w hw using fun b : F ↦ hFA b.2
  refine ⟨Set.range w, Set.finite_range w, fun {T} M hM hMs t ⟨a, ha⟩ ↦ ?_⟩
  -- the base change of `T`, and a point above `t`
  let T₁ : Over (Sp L) := Over.mk (pullback.snd T.hom u)
  let p : down u T₁ ⟶ T := Over.homMk (pullback.fst T.hom u) pullback.condition
  obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback t a ha.symm
  obtain ⟨b, hbF, hb⟩ := hcov (promote c T₁ (specializeLine 𝒳 p M))
    ⟨(neutral_promote c _).mpr (Neutral.specialize _ hM _),
      (based_promote s c hy _).mpr (Based.specialize _ _ _ hMs)⟩ z
  let T₂ : Over (Sp L) := Over.mk (T₁.left.fromSpecResidueField z ≫ T₁.hom)
  let f : T₂ ⟶ T₁ := Over.homMk (T₁.left.fromSpecResidueField z)
  have hf : Set.range f.left = {z} := Scheme.range_fromSpecResidueField z
  obtain ⟨g, hg⟩ := hb f hf.le
  refine ⟨w ⟨b, hbF⟩, ⟨_, rfl⟩, down u T₂, downMap u f ≫ p, downMap u g ≫ cartParam d, ?_, ?_⟩
  · obtain ⟨z', hz'⟩ : z ∈ Set.range f.left := hf.ge rfl
    refine ⟨z', ?_⟩
    show (f.left ≫ pullback.fst T.hom u) z' = t
    rw [Scheme.Hom.comp_apply, hz', hz]
  · apply (promote c T₂).injective
    rw [← specialize_baseLine, hg, map_sub, map_sub, map_sub, specialize_promote,
      specializeLine_specializeLine, PicZeroTranslates.specialize_cst, PicZeroTranslates.cst,
      PicCore.specializeLine_specializeLine, specialize_baseLine, specializeLine_specializeLine,
      specializeLine_specializeLine]
    congr 4
    ext
    have h₁ : f.left ≫ pullback.fst T.hom u ≫ T.hom = T₂.hom ≫ u := Over.w (downMap u f ≫ p)
    show (T₂.hom ≫ b.hom) ≫ d.hom = (f.left ≫ pullback.fst T.hom u) ≫ T.hom ≫ (w ⟨b, hbF⟩).hom
    have h₂ : b.hom ≫ d.hom = u ≫ (w ⟨b, hbF⟩).hom := hw ⟨b, hbF⟩
    rw [Category.assoc, h₂, ← Category.assoc, ← h₁]
    simp only [Category.assoc]

end Fibre

/-- **Translates of an open chart cover the relative `Pic⁰`.** Let `R` be a henselian discrete
valuation ring with algebraically closed residue field and `𝒳` an `R`-scheme with a section `s`,
such that the rigidified `Pic⁰` of the special and of the generic fibre are represented. Let `W`
be smooth over `R` and surjective onto `Spec R`, and `Q` a family that makes it an open chart of
the relative `Pic⁰` (the hypotheses `hn`, `hb`, `hinj`, `hloc` are the fields of
`RelPic.IsOpenChart`). Then there are `w_1, …, w_n ∈ W(R)` such that for every neutral based family
`M` on `𝒳 ×_R T` and every `t ∈ T` there is a map `f : T' → T` with `t` in its image such that the
pullback of `M - Q_{w_i}` along `f` comes from `W` for some `i`. -/
theorem exists_finite_translates {R : Type} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [HenselianLocalRing R]
    [IsAlgClosed (IsLocalRing.ResidueField R)] {𝒳 : SFT (Spec (.of R))} {s : SFT.base _ ⟶ 𝒳}
    {uκ : Sp (IsLocalRing.ResidueField R) ⟶ Spec (.of R)}
    (huκ : uκ = Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))
    {uK : Sp (FractionRing R) ⟶ Spec (.of R)}
    (huK : uK = Spec.map (CommRingCat.ofHom (algebraMap R (FractionRing R))))
    (hs : ∃ (y : PicCore.star _ ⟶ 𝒳.baseChange uκ) (D : AGp (Sp (IsLocalRing.ResidueField R)))
      (P : PicCore.Lines (𝒳.baseChange uκ) (PicCore.over D.alg)),
      PicCore.RepresentsZero (𝒳.baseChange uκ) y D P)
    (hη : ∃ (y : PicCore.star _ ⟶ 𝒳.baseChange uK) (D : AGp (Sp (FractionRing R)))
      (P : PicCore.Lines (𝒳.baseChange uK) (PicCore.over D.alg)),
      PicCore.RepresentsZero (𝒳.baseChange uK) y D P)
    {W : SFT (Spec (.of R))} {Q : Lines 𝒳 («over» W)} (hn : Neutral 𝒳 Q) (hb : Based 𝒳 s Q)
    (hinj : ∀ {T : Over (Spec (.of R))} (g g' : T ⟶ «over» W),
      specializeLine 𝒳 g Q = specializeLine 𝒳 g' Q → g = g')
    (hloc : ∀ {T : Over (Spec (.of R))} (M : Lines 𝒳 T), Neutral 𝒳 M → Based 𝒳 s M →
      ∃ V : T.left.Opens, ∀ {T' : Over (Spec (.of R))} (f : T' ⟶ T),
        (∃ g : T' ⟶ «over» W, specializeLine 𝒳 g Q = specializeLine 𝒳 f M) ↔
          Set.range f.left ⊆ (V : Set T.left))
    [Smooth W.π] [Surjective W.π] :
    ∃ (n : ℕ) (w : Fin n → (SFT.base (Spec (.of R)) ⟶ W)),
      ∀ {T : Over (Spec (.of R))} (M : Lines 𝒳 T), Neutral 𝒳 M → Based 𝒳 s M → ∀ t : T.left,
        ∃ (i : Fin n) (T' : Over (Spec (.of R))) (f : T' ⟶ T) (g : T' ⟶ «over» W),
          t ∈ Set.range f.left ∧ specializeLine 𝒳 g Q = specializeLine 𝒳 f
            (M - specializeLine 𝒳 (Over.homMk T.hom (by simp) : T ⟶ «over» (SFT.base _))
              (specializeLine 𝒳 (toOver (w i)) Q)) := by
  -- the closed point
  obtain ⟨y₁, D₁, P₁, r₁⟩ := hs
  obtain ⟨F₁, hF₁, h₁⟩ := exists_finite_translates_fibre hn hb hinj hloc (𝒳.cart uκ) r₁
    fun _ O hO ↦ HenselianSections.exists_special W huκ O hO
  -- the geometric generic point
  obtain ⟨y₂, D₂, P₂, r₂⟩ := hη
  let Ω := AlgebraicClosure (FractionRing R)
  let i : Sp Ω ⟶ Sp (FractionRing R) :=
    Spec.map (CommRingCat.ofHom (algebraMap (FractionRing R) Ω))
  let c := (𝒳.baseChange uK).cart i
  obtain ⟨x', hx'⟩ : ∃ x' : PicCore.star Ω ⟶ (𝒳.baseChange uK).baseChange i,
    x'.hom ≫ c.hom = i ≫ y₂.hom := exists_basePoint (S := Sp (FractionRing R)) c y₂
  obtain ⟨F₂, hF₂, h₂⟩ := exists_finite_translates_fibre hn hb hinj hloc (c.comp (𝒳.cart uK))
    (r₂.base c (D₂.cart i) hx')
    fun _ O hO ↦ HenselianSections.exists_geometric W (Ω := Ω) (by rw [huK]) O hO
  obtain ⟨n, w, -, hw⟩ := (hF₁.union hF₂).fin_param
  refine ⟨n, w, fun {T} M hM hMs t ↦ ?_⟩
  have key : ∃ w' ∈ F₁ ∪ F₂, ∃ (T' : Over (Spec (.of R))) (f : T' ⟶ T) (g : T' ⟶ «over» W),
      t ∈ Set.range f.left ∧ specializeLine 𝒳 g Q = specializeLine 𝒳 f
        (M - specializeLine 𝒳 (Over.homMk T.hom (by simp) : T ⟶ «over» (SFT.base _))
          (specializeLine 𝒳 (toOver w') Q)) := by
    by_cases ht : (show PrimeSpectrum R from T.hom t).asIdeal = ⊥
    · obtain ⟨w', hw', h⟩ := h₂ M hM hMs t ⟨(⊥ : PrimeSpectrum Ω), by
        rw [huK]
        apply PrimeSpectrum.ext
        rw [ht]
        ext a
        show algebraMap (FractionRing R) Ω (algebraMap R (FractionRing R) a) = 0 ↔ a = 0
        rw [map_eq_zero, map_eq_zero_iff _ (IsFractionRing.injective R _)]⟩
      exact ⟨w', .inr hw', h⟩
    · obtain ⟨w', hw', h⟩ := h₁ M hM hMs t
        ⟨(⊥ : PrimeSpectrum (IsLocalRing.ResidueField R)), by
          rw [huκ]
          apply PrimeSpectrum.ext
          rw [IsLocalRing.eq_maximalIdeal ((show PrimeSpectrum R from T.hom t).2.isMaximal ht)]
          ext a
          exact IsLocalRing.residue_eq_zero_iff a⟩
      exact ⟨w', .inl hw', h⟩
  obtain ⟨w', hw', h⟩ := key
  obtain ⟨j, rfl⟩ := hw.ge hw'
  exact ⟨j, h⟩

end SectionConjecture.RelPic
