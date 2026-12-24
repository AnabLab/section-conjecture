import SectionConjecture.PartI.SplitLocalStatements
import SectionConjecture.Foundations.JacobianPullback
import SectionConjecture.Foundations.RowCharacters

/-!
# The isogeny relation (eq:splitisog) of Lemma 4.1

Step B of the proof of Lemma 4.1 (`lem:splitgood`, #873; plan on #716), splitlocal.tex
l.157–173. In the setting of `PartI/SplitLocal.lean`, let `A = L/p^b L ⊆ T_{b,n}` (`connQuot`)
and fix a set `R` of representatives of the unit orbits of the rows `χ : A → ℤ/p^b` which are
nonzero modulo `p` on `W`. For each `χ ∈ R` let `D_{χ,n}` be the quotient of `C_n` by the
preimage of `ker χ` (a `CoverQuotient` at level `p^n`, a parameter until the covers of #718
exist), and `q_χ : Z_n → D_{χ,n}` the induced map (`rowMap`). Put `t_χ = q_{χ,*} i_n` and
`s_χ = a_n q_χ^*`. Then
`Σ_χ s_χ t_χ = [(|A| / p^b) |W/(W ∩ pL)|]` on `B_n` (`splitisog`).
For `L` of rank `c` and `|W/(W ∩ pL)| = p^f` the factor is the draft's `p^{(c-1)b+f}`.

* `connQuot`, `Row`, `wSel`: the group `A = L/p^bL ⊆ T_{b,n}`, its rows, and `W' = p^{b-1} W`
  inside `A`; a row is nonzero on `W'` iff it is nonzero modulo `p` on `W`;
* `rowKernel χ ⊆ T_{b,n}` and `rowSubgroup χ ⊆ J[p^n](Ω)`: `ker χ` and its preimage, the group of
  the quotient `C_n → D_{χ,n}`;
* `rowMap qZ qD : Z_n → D_{χ,n}` and `rowDeck qZ χ`, the deck transformations of `Z_n` by
  `ker χ`; `isQuotient_rowMap`: over `Ω`, `q_χ` is the quotient by them;
* `rowPullbackΩ`, the pullback `q_χ^*` over `Ω` (`pullbackAt`), and `rowPullback`, its descent to
  `k`: an endomorphism over `k` whose base change is `rowPullbackΩ`, if one exists, else `0`;
* `rowPush = t_χ`, `rowPull = s_χ`;
* `baseChange_pushforward_comp_rowPullback`: `q_χ^* q_{χ,*} = Σ_{g ∈ ker χ} [g]` over `Ω`;
* `splitisog`: (eq:splitisog). The hypotheses besides the setting are: `T_{b,n}` is finite,
  it acts faithfully on `Z_n` through `A`, and `E` and the `q_χ^*` are defined over `k`; the
  docstring of `splitisog` says what discharges each.

The character identity in `ℤ[A]` is `RowCharacters.projector_mul_sum_ker`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped Pointwise TauCeti.AlgebraicGeometry.AbelianVariety.Hom

namespace SectionConjecture.SplitIsog

open LocalCover SplitLocal SmoothProjCurve AbelJacobiSystem

variable {k : Type} [Field k] {X : SmoothProjCurve k} {𝒥 : X.AbelJacobiSystem} {z : X.Point k}
  {O : ValuationSubring k} {𝒢 : GoodModels 𝒥 z O}
  {Ω : Type} [Field Ω] [Algebra k Ω] {V : ValuationSubring Ω}
  {hV : V.comap (algebraMap k Ω) = O} {p : ℕ} [Fact p.Prime] {b n : ℕ}

/-! ### The group `A = L/p^b L` and its rows -/

variable (𝒢 hV p b n) in
/-- **`A = L/p^b L ⊆ T_{b,n}`**: the image of `L` in `T_{b,n} = T/(p^b L + p^n T)`. -/
def connQuot : Submodule ℤ_[p] (levelQuot 𝒥 z 𝒢 hV p b n) :=
  (connected 𝒥 z 𝒢 hV p).map (levelSubmodule 𝒥 z 𝒢 hV p b n).mkQ

variable (𝒢 hV p b n) in
/-- A row `χ : A = L/p^b L → ℤ/p^b`. -/
abbrev Row : Type :=
  connQuot 𝒢 hV p b n →+ ZMod (p ^ b)

variable (𝒢 hV p b n) in
/-- **`W' = p^{b-1} W` inside `A`**: the elements `p^{b-1} w`, `w ∈ W`, of `wImage`, as a subgroup
of `A`. A row is nonzero on `W'` iff it is nonzero modulo `p` on `W`. -/
def wSel (W : Submodule ℤ_[p] (tate 𝒥 Ω p)) : AddSubgroup (connQuot 𝒢 hV p b n) :=
  (wImage 𝒢 hV p b n W).toAddSubgroup.comap (connQuot 𝒢 hV p b n).subtype.toAddMonoidHom

/-- `ker χ ⊆ A`, as a subgroup of `T_{b,n}`. -/
def rowKernel (χ : Row 𝒢 hV p b n) : AddSubgroup (levelQuot 𝒥 z 𝒢 hV p b n) :=
  χ.ker.map (connQuot 𝒢 hV p b n).subtype.toAddMonoidHom

/-- **The group of `C_n → D_{χ,n}`**: the image in `J[p^n](Ω)` of the preimage of `ker χ` in
`T`. It contains the group `p^b L + p^n T` of `Z_n`. -/
def rowSubgroup (χ : Row 𝒢 hV p b n) : AddSubgroup (Torsion 𝒥 Ω (p ^ n)) :=
  ((rowKernel χ).comap (levelSubmodule 𝒥 z 𝒢 hV p b n).mkQ.toAddMonoidHom).map
    (torsionPoint 𝒥 p n)

/-- The group of `Z_n` maps into that of `D_{χ,n}`. -/
theorem map_le_rowSubgroup (χ : Row 𝒢 hV p b n) :
    (subgroupOf 𝒥 p (levelSubmodule 𝒥 z 𝒢 hV p b n) n).map
      (torsionMap 𝒥 (mul_one (p ^ n)).symm) ≤ rowSubgroup χ := by
  rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
  refine ⟨t, ?_, Subtype.ext (one_smul ℕ _).symm⟩
  change Submodule.Quotient.mk t ∈ rowKernel χ
  rw [(Submodule.Quotient.mk_eq_zero _).mpr ht]
  exact (rowKernel χ).zero_mem

/-! ### The map `q_χ : Z_n → D_{χ,n}` and its deck group -/

/-- **`q_χ : Z_n → D_{χ,n}`** (splitlocal.tex l.108–113), induced by the identity of `C_n`. -/
def rowMap {χ : Row 𝒢 hV p b n} (qZ : ZQuotient 𝒥 z 𝒢 Ω hV p b n)
    (qD : CoverQuotient 𝒥 z Ω (p ^ n) (rowSubgroup χ)) : qZ.curve.toOver ⟶ qD.curve.toOver :=
  qZ.map qD (mul_one (p ^ n)).symm (map_le_rowSubgroup χ)

/-- **The deck transformations of `Z_n` by `ker χ`**: the image of `ker χ ⊆ T_{b,n}` in
`Aut((Z_n)_Ω)`. -/
def rowDeck (qZ : ZQuotient 𝒥 z 𝒢 Ω hV p b n) (χ : Row 𝒢 hV p b n) :
    Subgroup (Aut (qZ.curve.baseChange Ω)) :=
  AddSubgroup.toSubgroup ((rowKernel χ).map (deckQuot qZ))

theorem finite_rowDeck [Finite (levelQuot 𝒥 z 𝒢 hV p b n)] (qZ : ZQuotient 𝒥 z 𝒢 Ω hV p b n)
    (χ : Row 𝒢 hV p b n) : Finite (rowDeck qZ χ) := by
  refine Finite.of_surjective (α := rowKernel χ)
    (fun x ↦ ⟨Additive.toMul (deckQuot qZ x), ⟨x, x.2, rfl⟩⟩) ?_
  rintro ⟨τ, x, hx, hτ⟩
  exact ⟨⟨x, hx⟩, Subtype.ext (congrArg Additive.toMul hτ)⟩

/-- An element of `rowSubgroup χ` acts on `Z_n` through `rowDeck`. -/
theorem deck_mem_rowDeck (qZ : ZQuotient 𝒥 z 𝒢 Ω hV p b n) {χ : Row 𝒢 hV p b n}
    {s : Torsion 𝒥 Ω (p ^ n)} (hs : s ∈ rowSubgroup χ) :
    qZ.deck (Multiplicative.ofAdd s) ∈ rowDeck qZ χ := by
  obtain ⟨t, ht, rfl⟩ := hs
  exact ⟨Submodule.Quotient.mk t, ht, rfl⟩

/-- An element of `rowDeck` is the deck transformation of an element of `rowSubgroup χ`. -/
theorem exists_of_mem_rowDeck (qZ : ZQuotient 𝒥 z 𝒢 Ω hV p b n) {χ : Row 𝒢 hV p b n}
    {τ : Aut (qZ.curve.baseChange Ω)} (hτ : τ ∈ rowDeck qZ χ) :
    ∃ s ∈ rowSubgroup χ, qZ.deck (Multiplicative.ofAdd s) = τ := by
  obtain ⟨x, hx, hτ⟩ := hτ
  obtain ⟨t, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact ⟨torsionPoint 𝒥 p n t, ⟨t, hx, rfl⟩, congrArg Additive.toMul hτ⟩

/-- **`q_χ` is the quotient by `ker χ` over `Ω`**: the deck transformations by `ker χ` act over
`D_{χ,n}`, and invariant morphisms to abelian varieties factor through `q_χ`, by the universal
properties of `Z_n` and `D_{χ,n}` as quotients of `C_n`. -/
theorem isQuotient_rowMap {χ : Row 𝒢 hV p b n} (qZ : ZQuotient 𝒥 z 𝒢 Ω hV p b n)
    (qD : CoverQuotient 𝒥 z Ω (p ^ n) (rowSubgroup χ)) :
    IsQuotient (baseChangeMap (rowMap qZ qD) Ω) (rowDeck qZ χ) := by
  have hπ : (baseChangeOver k Ω).map qZ.π ≫ baseChangeMap (rowMap qZ qD) Ω =
      (baseChangeOver k Ω).map qD.π := by
    rw [← Functor.map_comp, rowMap, CoverQuotient.π_map, LocalCover.map_one, Category.id_comp]
  refine ⟨fun τ hτ ↦ ?_, fun B f hf ↦ ?_⟩
  · obtain ⟨s, hs, rfl⟩ := exists_of_mem_rowDeck qZ hτ
    change qZ.deckHom s ≫ baseChangeMap (rowMap qZ qD) Ω = baseChangeMap (rowMap qZ qD) Ω
    rw [rowMap, CoverQuotient.deckHom_map, qD.deckHom_of_mem, Category.comp_id]
    rw [show torsionMap 𝒥 (mul_one (p ^ n)).symm s = s from Subtype.ext (one_smul ℕ _)]
    exact hs
  · have hF : ∀ s ∈ rowSubgroup χ,
        translateT 𝒥 z s ≫ (baseChangeOver k Ω).map qZ.π ≫ f =
          (baseChangeOver k Ω).map qZ.π ≫ f := by
      intro s hs
      rw [← CoverQuotient.π_deckHom_assoc]
      congr 1
      exact hf _ (deck_mem_rowDeck qZ hs)
    refine ⟨qD.liftΩ _ hF, ?_, fun g hg ↦ ?_⟩
    · apply qZ.homΩ_ext
      rw [reassoc_of% hπ, CoverQuotient.π_liftΩ]
    · apply qD.homΩ_ext
      rw [CoverQuotient.π_liftΩ, ← hπ, Category.assoc, hg]

/-! ### Pullback and pushforward -/

/-- **`q_χ^*` over `Ω`**: the pullback along the quotient `q_χ` by `ker χ` (`pullbackAt`), at the
base point of `Z_n`. -/
def rowPullbackΩ [Finite (levelQuot 𝒥 z 𝒢 hV p b n)] {χ : Row 𝒢 hV p b n}
    (qZ : ZQuotient 𝒥 z 𝒢 Ω hV p b n) (𝒥Z : qZ.curve.AbelJacobiSystem)
    (qD : CoverQuotient 𝒥 z Ω (p ^ n) (rowSubgroup χ)) (𝒥D : qD.curve.AbelJacobiSystem) :
    𝒥D.J.baseChange Ω ⟶ 𝒥Z.J.baseChange Ω :=
  haveI := finite_rowDeck qZ χ
  haveI := Fintype.ofFinite (rowDeck qZ χ)
  𝒥D.pullbackAt 𝒥Z (baseChangeMap (rowMap qZ qD) Ω) (rowDeck qZ χ) qZ.basePointΩ

open Classical in
/-- **`q_χ^*` over `k`**: a homomorphism over `k` whose base change to `Ω` is `rowPullbackΩ`, if
one exists, and `0` otherwise. Base change is injective, so it is unique. -/
def rowPullback [Finite (levelQuot 𝒥 z 𝒢 hV p b n)] {χ : Row 𝒢 hV p b n}
    (qZ : ZQuotient 𝒥 z 𝒢 Ω hV p b n) (𝒥Z : qZ.curve.AbelJacobiSystem)
    (qD : CoverQuotient 𝒥 z Ω (p ^ n) (rowSubgroup χ)) (𝒥D : qD.curve.AbelJacobiSystem) :
    𝒥D.J ⟶ 𝒥Z.J :=
  if h : ∃ g : 𝒥D.J ⟶ 𝒥Z.J, AbelianVariety.Hom.baseChange g Ω = rowPullbackΩ qZ 𝒥Z qD 𝒥D then
    h.choose else 1

/-- **`t_χ = q_{χ,*} i_n : B_n → J_{D_{χ,n}}`** (splitlocal.tex l.161–163). -/
def rowPush [PerfectField k] {χ : Row 𝒢 hV p b n} (qZ : ZQuotient 𝒥 z 𝒢 Ω hV p b n)
    (𝒥Z : qZ.curve.AbelJacobiSystem) (W : Submodule ℤ_[p] (tate 𝒥 Ω p))
    (qD : CoverQuotient 𝒥 z Ω (p ^ n) (rowSubgroup χ)) (𝒥D : qD.curve.AbelJacobiSystem) :
    imageAV qZ 𝒥Z W ⟶ 𝒥D.J :=
  imageIncl qZ 𝒥Z W ≫ 𝒥Z.pushforward 𝒥D (rowMap qZ qD)

/-- **`s_χ = a_n q_χ^* : J_{D_{χ,n}} → B_n`** (splitlocal.tex l.161–163). -/
def rowPull [Finite (levelQuot 𝒥 z 𝒢 hV p b n)] {χ : Row 𝒢 hV p b n}
    (qZ : ZQuotient 𝒥 z 𝒢 Ω hV p b n) (𝒥Z : qZ.curve.AbelJacobiSystem)
    (W : Submodule ℤ_[p] (tate 𝒥 Ω p))
    (qD : CoverQuotient 𝒥 z Ω (p ^ n) (rowSubgroup χ)) (𝒥D : qD.curve.AbelJacobiSystem) :
    𝒥D.J ⟶ imageAV qZ 𝒥Z W :=
  rowPullback qZ 𝒥Z qD 𝒥D ≫ imageProj qZ 𝒥Z W

/-- **`q_χ^* q_{χ,*} = Σ_{g ∈ ker χ} [g]`** over `Ω` ("norm and pullback sum over `ker χ`",
splitlocal.tex l.167), if `T_{b,n}` acts faithfully on `Z_n` through `A` and `q_χ^*` is
defined over `k`. -/
theorem baseChange_pushforward_comp_rowPullback [PerfectField k]
    [Finite (levelQuot 𝒥 z 𝒢 hV p b n)] {χ : Row 𝒢 hV p b n} (qZ : ZQuotient 𝒥 z 𝒢 Ω hV p b n)
    (𝒥Z : qZ.curve.AbelJacobiSystem) (qD : CoverQuotient 𝒥 z Ω (p ^ n) (rowSubgroup χ))
    (𝒥D : qD.curve.AbelJacobiSystem)
    (hfaith : ∀ x ∈ connQuot 𝒢 hV p b n, deckQuot qZ x = 0 → x = 0)
    (hq : ∃ g : 𝒥D.J ⟶ 𝒥Z.J, AbelianVariety.Hom.baseChange g Ω = rowPullbackΩ qZ 𝒥Z qD 𝒥D) :
    AbelianVariety.End.baseChange 𝒥Z.J Ω
        (AbelianVariety.End.ofHom (𝒥Z.pushforward 𝒥D (rowMap qZ qD) ≫ rowPullback qZ 𝒥Z qD 𝒥D)) =
      ∑ᶠ g ∈ (χ.ker : Set (connQuot 𝒢 hV p b n)),
        𝒥Z.autAction Ω qZ.basePointΩ (Additive.toMul (deckQuot qZ g)) := by
  classical
  have := finite_rowDeck qZ χ
  let := Fintype.ofFinite (rowDeck qZ χ)
  have hpull : AbelianVariety.Hom.baseChange (rowPullback qZ 𝒥Z qD 𝒥D) Ω =
      rowPullbackΩ qZ 𝒥Z qD 𝒥D := by
    rw [rowPullback, dite_eq_left hq]
    exact hq.choose_spec
  have hprod : 𝒥Z.pushforwardAt 𝒥D Ω (baseChangeMap (rowMap qZ qD) Ω) qZ.basePointΩ ≫
      rowPullbackΩ qZ 𝒥Z qD 𝒥D =
        ∏ τ : rowDeck qZ χ, 𝒥Z.pushforwardAt 𝒥Z Ω τ.val.hom qZ.basePointΩ :=
    pushforwardAt_comp_pullbackAt 𝒥D 𝒥Z (isQuotient_rowMap qZ qD) qZ.basePointΩ
  rw [AbelianVariety.End.baseChange_ofHom, AbelianVariety.Hom.baseChange_comp,
    baseChange_pushforward 𝒥Z 𝒥D _ Ω qZ.basePointΩ, hpull, hprod]
  change Additive.ofMul (∏ τ ∈ Finset.univ, _) = _
  rw [ofMul_prod]
  change ∑ τ : rowDeck qZ χ, 𝒥Z.autAction Ω qZ.basePointΩ τ = _
  rw [← finsum_eq_sum_of_fintype]
  refine (finsum_set_coe_eq_finsum_mem (f := fun τ ↦ 𝒥Z.autAction Ω qZ.basePointΩ τ)
    (rowDeck qZ χ : Set (Aut (qZ.curve.baseChange Ω)))).trans ?_
  have himage : (rowDeck qZ χ : Set (Aut (qZ.curve.baseChange Ω))) =
      (fun c : connQuot 𝒢 hV p b n ↦ Additive.toMul (deckQuot qZ (c : levelQuot 𝒥 z 𝒢 hV p b n)))
        '' (χ.ker : Set (connQuot 𝒢 hV p b n)) := by
    ext τ
    constructor
    · rintro ⟨x, ⟨c, hc, rfl⟩, hτ⟩
      exact ⟨c, hc, congrArg Additive.toMul hτ⟩
    · rintro ⟨c, hc, rfl⟩
      exact ⟨c, ⟨c, hc, rfl⟩, rfl⟩
  have hinj : Set.InjOn
      (fun c : connQuot 𝒢 hV p b n ↦ Additive.toMul (deckQuot qZ (c : levelQuot 𝒥 z 𝒢 hV p b n)))
        (χ.ker : Set (connQuot 𝒢 hV p b n)) := by
    intro c₁ _ c₂ _ h
    have h0 : deckQuot qZ ((c₁ - c₂ : connQuot 𝒢 hV p b n) : levelQuot 𝒥 z 𝒢 hV p b n) = 0 := by
      rw [Submodule.coe_sub, map_sub, sub_eq_zero]
      exact congrArg Additive.ofMul h
    exact sub_eq_zero.mp (Subtype.ext (hfaith _ (c₁ - c₂).2 h0))
  rw [himage, finsum_mem_image hinj]

/-! ### The isogeny relation -/

/-- `a_n` is an epimorphism and `i_n` a monomorphism: `a_n f i_n = a_n g i_n` implies `f = g`. -/
theorem eq_of_imageProj_comp_comp_imageIncl (qZ : ZQuotient 𝒥 z 𝒢 Ω hV p b n)
    (𝒥Z : qZ.curve.AbelJacobiSystem) (W : Submodule ℤ_[p] (tate 𝒥 Ω p))
    {f g : imageAV qZ 𝒥Z W ⟶ imageAV qZ 𝒥Z W}
    (h : imageProj qZ 𝒥Z W ≫ f ≫ imageIncl qZ 𝒥Z W = imageProj qZ 𝒥Z W ≫ g ≫ imageIncl qZ 𝒥Z W) :
    f = g := by
  have ha : Surjective (AbelianVariety.Hom.toSchemeHom (imageProj qZ 𝒥Z W)) :=
    surjective_imageProj qZ 𝒥Z W
  have hi : IsClosedImmersion (AbelianVariety.Hom.toSchemeHom (imageIncl qZ 𝒥Z W)) :=
    isClosedImmersion_imageIncl qZ 𝒥Z W
  have hi' : f ≫ imageIncl qZ 𝒥Z W = g ≫ imageIncl qZ 𝒥Z W := by
    apply AbelianVariety.Hom.ext
    have h' := congrArg AbelianVariety.Hom.toSchemeHom h
    simp only [AbelianVariety.Hom.toSchemeHom_comp] at h' ⊢
    refine ext_of_isDominant_of_isSeparated 𝒥Z.J.toOver.hom ?_
      (AbelianVariety.Hom.toSchemeHom (imageProj qZ 𝒥Z W)) ?_
    · simp only [Category.assoc, AbelianVariety.Hom.toSchemeHom_comp_hom]
    · simpa only [Category.assoc] using h'
  apply AbelianVariety.Hom.ext
  have h' := congrArg AbelianVariety.Hom.toSchemeHom hi'
  simp only [AbelianVariety.Hom.toSchemeHom_comp] at h'
  exact (cancel_mono _).mp h'

/-- The action `[·]` of `A ⊆ T_{b,n}` on `(J'_n)_Ω` by deck transformations. -/
def deckRep (qZ : ZQuotient 𝒥 z 𝒢 Ω hV p b n) (𝒥Z : qZ.curve.AbelJacobiSystem) :
    Multiplicative (connQuot 𝒢 hV p b n) →* AbelianVariety.End (𝒥Z.J.baseChange Ω) where
  toFun x := 𝒥Z.autAction Ω qZ.basePointΩ
    (Additive.toMul (deckQuot qZ ((x.toAdd : connQuot 𝒢 hV p b n) : levelQuot 𝒥 z 𝒢 hV p b n)))
  map_one' := by
    simp only [toAdd_one, ZeroMemClass.coe_zero, map_zero, toMul_zero, _root_.map_one]
  map_mul' x y := by
    rw [toAdd_mul, Submodule.coe_add, autAction_deckQuot_add]

/-- `p^b` kills `A`. -/
theorem pow_smul_connQuot (a : connQuot 𝒢 hV p b n) : p ^ b • a = 0 := by
  obtain ⟨_, ⟨l, hl, rfl⟩⟩ := a
  apply Subtype.ext
  change p ^ b • Submodule.Quotient.mk l = 0
  rw [← Nat.cast_smul_eq_nsmul ℤ_[p], ← Submodule.Quotient.mk_smul,
    Submodule.Quotient.mk_eq_zero, Nat.cast_pow]
  exact Submodule.mem_sup_left (Submodule.smul_mem_pointwise_smul _ _ _ hl)

/-- `wImage ⊆ A` for `W ⊆ L`. -/
theorem wImage_le_connQuot {W : Submodule ℤ_[p] (tate 𝒥 Ω p)}
    (hWL : W ≤ connected 𝒥 z 𝒢 hV p) : wImage 𝒢 hV p b n W ≤ connQuot 𝒢 hV p b n := by
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨w, hw, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hy
  exact ⟨_, Submodule.smul_mem _ _ (hWL hw), rfl⟩

/-- The elements of `W'` are `p^{b-1}`-multiples in `A`. -/
theorem exists_eq_pow_smul_of_mem_wSel {W : Submodule ℤ_[p] (tate 𝒥 Ω p)}
    (hWL : W ≤ connected 𝒥 z 𝒢 hV p) {x : connQuot 𝒢 hV p b n} (hx : x ∈ wSel 𝒢 hV p b n W) :
    ∃ a, x = p ^ (b - 1) • a := by
  obtain ⟨y, hy, hyx⟩ := hx
  obtain ⟨w, hw, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hy
  refine ⟨⟨Submodule.Quotient.mk w, w, hWL hw, rfl⟩, Subtype.ext ?_⟩
  change (x : levelQuot 𝒥 z 𝒢 hV p b n) = p ^ (b - 1) • Submodule.Quotient.mk w
  refine hyx.symm.trans ?_
  rw [← Nat.cast_smul_eq_nsmul ℤ_[p], Nat.cast_pow]
  rfl

/-- `|W| E` in terms of `W' ⊆ A` and `deckRep`. -/
theorem projectorNum_eq {W : Submodule ℤ_[p] (tate 𝒥 Ω p)} (hWL : W ≤ connected 𝒥 z 𝒢 hV p)
    (qZ : ZQuotient 𝒥 z 𝒢 Ω hV p b n) (𝒥Z : qZ.curve.AbelJacobiSystem) :
    projectorNum qZ 𝒥Z W = (Nat.card (wSel 𝒢 hV p b n W) : AbelianVariety.End _) -
      ∑ᶠ w ∈ (wSel 𝒢 hV p b n W : Set (connQuot 𝒢 hV p b n)),
        deckRep qZ 𝒥Z (Multiplicative.ofAdd w) := by
  have hle := wImage_le_connQuot (b := b) (n := n) hWL
  have hcard : Nat.card (wSel 𝒢 hV p b n W) = Nat.card (wImage 𝒢 hV p b n W) :=
    Nat.card_congr
      { toFun := fun w ↦ ⟨w.1.1, w.2⟩
        invFun := fun x ↦ ⟨⟨x.1, hle x.2⟩, x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have himage : (wImage 𝒢 hV p b n W : Set (levelQuot 𝒥 z 𝒢 hV p b n)) =
      Subtype.val '' (wSel 𝒢 hV p b n W : Set (connQuot 𝒢 hV p b n)) := by
    ext x
    exact ⟨fun hx ↦ ⟨⟨x, hle hx⟩, hx, rfl⟩, by rintro ⟨w, hw, rfl⟩; exact hw⟩
  rw [projectorNum, hcard, zsmul_one, Int.cast_natCast, himage,
    finsum_mem_image Subtype.val_injective.injOn]
  rfl

/-- **(eq:splitisog)** `Σ_χ s_χ t_χ = [p^{(c-1)b+f}]` on `B_n` (splitlocal.tex l.157–173), with
`p^{(c-1)b} = |A| / p^b` and `p^f = |W/(W ∩ pL)| = |wImage|` (`card_wImage`). Here `R` is a set of
representatives of the unit orbits of the rows `χ : A → ℤ/p^b` that are nonzero modulo `p` on
`W`, `D_{χ,n} = C_n / rowSubgroup χ` and `t_χ = q_{χ,*} i_n`, `s_χ = a_n q_χ^*`.

The hypotheses besides the setting, and what discharges them:
* `[Finite (levelQuot …)]`: `T_{b,n}` is a quotient of `T/p^n T`, which is `J[p^n](Ω)` for
  `Ω` algebraically closed of characteristic `0`, and `J[p^n](Ω)` is finite (for instance
  `finite_and_surjective_torsionReduction` over a good model).
* `hfaith`: `T_{b,n}` acts faithfully on `Z_n`. `C_n → X` is a geometrically connected Galois
  cover with group `J[p^n]`, so `J[p^n]/H` acts faithfully on `C_n / H`; only the elements of
  `A ⊆ T_{b,n}` are needed.
* `hE`: `E` is defined over `k`. This is `exists_smallE_descent` (for `L` and `W` stable under
  `Aut(Ω/k)`).
* `hq`: `q_χ^*` is defined over `k`. This is the descent step of `exists_smallE_descent`:
  `q_χ^*` over `Ω` is fixed by `Aut(Ω/k)` when `rowSubgroup χ` and the group of `Z_n` are
  Galois stable, since then `σ` conjugates the deck group by `ker χ` to itself and fixes
  `q_χ` and the base point. A homomorphism over `Ω` fixed by `Aut(Ω/k)` is defined over `k`
  (rigidity and Galois descent). When `Ω/k` is Galois (e.g. `Ω = k̄`), this descent is the
  standard result `Standard.exists_galoisDescent_hom_of_isGalois` of #813 (descent of
  morphisms along a Galois extension), applied to the underlying morphism of schemes.

Proof (l.167–173): `a_n s_χ t_χ i_n = (p^f E) q_χ^* q_{χ,*} (p^f E)` and
`q_χ^* q_{χ,*} = Σ_{g ∈ ker χ} [g]` (`baseChange_pushforward_comp_rowPullback`), so by the
character identity `RowCharacters.projector_mul_sum_ker` and `(p^f E)² = p^f (p^f E)`, the sum
over `χ` is `a_n [|A|/p^b · p^f] i_n`; cancel the surjection `a_n` and the closed immersion
`i_n`. -/
theorem splitisog [PerfectField k] [Finite (levelQuot 𝒥 z 𝒢 hV p b n)] (hb : 1 ≤ b)
    (qZ : ZQuotient 𝒥 z 𝒢 Ω hV p b n) (𝒥Z : qZ.curve.AbelJacobiSystem)
    (W : Submodule ℤ_[p] (tate 𝒥 Ω p)) (hWL : W ≤ connected 𝒥 z 𝒢 hV p)
    (hfaith : ∀ x ∈ connQuot 𝒢 hV p b n, deckQuot qZ x = 0 → x = 0)
    (R : Finset (Row 𝒢 hV p b n)) (hR : RowCharacters.IsOrbitReps (wSel 𝒢 hV p b n W) R)
    (qD : ∀ χ : R, CoverQuotient 𝒥 z Ω (p ^ n) (rowSubgroup χ.1))
    (𝒥D : ∀ χ : R, (qD χ).curve.AbelJacobiSystem)
    (hE : ∃ e : AbelianVariety.End 𝒥Z.J,
      AbelianVariety.End.baseChange 𝒥Z.J Ω e = projectorNum qZ 𝒥Z W)
    (hq : ∀ χ : R, ∃ g : (𝒥D χ).J ⟶ 𝒥Z.J,
      AbelianVariety.Hom.baseChange g Ω = rowPullbackΩ qZ 𝒥Z (qD χ) (𝒥D χ)) :
    ∑ χ : R, AbelianVariety.End.ofHom
        (rowPush qZ 𝒥Z W (qD χ) (𝒥D χ) ≫ rowPull qZ 𝒥Z W (qD χ) (𝒥D χ)) =
      ((Nat.card (connQuot 𝒢 hV p b n) / p ^ b * Nat.card (wImage 𝒢 hV p b n W) : ℕ) :
        AbelianVariety.End (imageAV qZ 𝒥Z W)) := by
  set a := imageProj qZ 𝒥Z W
  set i := imageIncl qZ 𝒥Z W
  set e := smallE qZ 𝒥Z W
  set N₀ := Nat.card (connQuot 𝒢 hV p b n) / p ^ b
  set P : R → AbelianVariety.End 𝒥Z.J := fun χ ↦ AbelianVariety.End.ofHom
    (𝒥Z.pushforward (𝒥D χ) (rowMap qZ (qD χ)) ≫ rowPullback qZ 𝒥Z (qD χ) (𝒥D χ))
  let Φ : (imageAV qZ 𝒥Z W ⟶ imageAV qZ 𝒥Z W) →* (𝒥Z.J ⟶ 𝒥Z.J) :=
    (AbelianVariety.Hom.leftComp _ a).comp (AbelianVariety.Hom.rightComp _ i)
  have hΦ (f) : Φ f = a ≫ f ≫ i := rfl
  have hai : a ≫ i = AbelianVariety.End.toHom e := imageProj_imageIncl qZ 𝒥Z W
  have hterm (χ : R) : AbelianVariety.End.ofHom
      (Φ (rowPush qZ 𝒥Z W (qD χ) (𝒥D χ) ≫ rowPull qZ 𝒥Z W (qD χ) (𝒥D χ))) = e * P χ * e := by
    rw [hΦ, rowPush, rowPull]
    simp only [Category.assoc]
    rw [← Category.assoc a i, hai, AbelianVariety.End.ofHom_comp, ← Category.assoc,
      AbelianVariety.End.ofHom_comp]
    rfl
  -- the identity in `End J'_n`
  have key : ∑ χ : R, e * P χ * e = (N₀ * Nat.card (wImage 𝒢 hV p b n W)) • e := by
    apply AbelianVariety.End.toHom_injective
    apply AbelianVariety.baseChange_injective (L := Ω)
    rw [← AbelianVariety.End.toHom_baseChange, ← AbelianVariety.End.toHom_baseChange, map_sum,
      map_nsmul]
    have he : AbelianVariety.End.baseChange 𝒥Z.J Ω e = projectorNum qZ 𝒥Z W :=
      baseChange_smallE qZ 𝒥Z W hE
    simp only [map_mul, he]
    have hP (χ : R) : AbelianVariety.End.baseChange 𝒥Z.J Ω (P χ) =
        ∑ᶠ g ∈ (χ.1.ker : Set (connQuot 𝒢 hV p b n)), deckRep qZ 𝒥Z (Multiplicative.ofAdd g) :=
      baseChange_pushforward_comp_rowPullback qZ 𝒥Z (qD χ) (𝒥D χ) hfaith (hq χ)
    simp only [hP]
    rw [← Finset.sum_mul, ← Finset.mul_sum,
      Finset.sum_coe_sort R (fun χ ↦ ∑ᶠ g ∈ (χ.ker : Set (connQuot 𝒢 hV p b n)),
        deckRep qZ 𝒥Z (Multiplicative.ofAdd g)),
      projectorNum_eq hWL qZ 𝒥Z]
    rw [RowCharacters.projector_mul_sum_ker (deckRep qZ 𝒥Z) hb pow_smul_connQuot
      (wSel 𝒢 hV p b n W) (fun _ hx ↦ exists_eq_pow_smul_of_mem_wSel hWL hx) R hR,
      ← projectorNum_eq hWL qZ 𝒥Z, mul_assoc, projectorNum_mul_self, nsmul_eq_mul, nsmul_eq_mul,
      Nat.cast_mul, mul_assoc]
  apply AbelianVariety.End.toHom_injective
  apply eq_of_imageProj_comp_comp_imageIncl qZ 𝒥Z W
  rw [← hΦ, ← hΦ]
  have hl : AbelianVariety.End.ofHom (Φ (AbelianVariety.End.toHom (∑ χ : R,
      AbelianVariety.End.ofHom
        (rowPush qZ 𝒥Z W (qD χ) (𝒥D χ) ≫ rowPull qZ 𝒥Z W (qD χ) (𝒥D χ))))) =
      ∑ χ : R, e * P χ * e := by
    change Additive.ofMul (Φ (Additive.toMul (∑ χ : R, Additive.ofMul _))) = _
    rw [toMul_sum, map_prod, ofMul_prod]
    exact Finset.sum_congr rfl fun χ _ ↦ hterm χ
  have hr : AbelianVariety.End.ofHom (Φ (AbelianVariety.End.toHom
      ((N₀ * Nat.card (wImage 𝒢 hV p b n W) : ℕ) : AbelianVariety.End (imageAV qZ 𝒥Z W)))) =
      (N₀ * Nat.card (wImage 𝒢 hV p b n W)) • e := by
    rw [AbelianVariety.End.toHom_natCast, map_pow, hΦ, Category.id_comp, hai]
    rfl
  exact congrArg AbelianVariety.End.toHom (hl.trans (key.trans hr.symm))

end SectionConjecture.SplitIsog
