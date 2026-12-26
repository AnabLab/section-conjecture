import SectionConjecture.Standard.GoodReductionDescent.SpecialFibre
import OAI.AlgebraicGeometry.FunctionFieldBSD.WeilDivisors.Extend

/-!
# Extending line bundles and sections from the generic fibre

Let `Z` be a smooth integral scheme over a discrete valuation ring, with geometrically connected
fibres, and `j : Y → Z` its generic fibre.

* `exists_extension_line`: a line bundle on `Y` with a nonzero section extends to `Z`, in such a way
  that the section extends to one that does not vanish at the generic point of the special fibre.
* `eq_top_of_codim`: on a normal separated noetherian integral scheme, an affine open subset that
  contains all points of codimension one is everything.
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry OAI.NumberTheory.Transcendence
open IsLocalRing (closedPoint)
open LineBundle Scheme
open OAI.AlgebraicGeometry.AbelianScheme.HomExtensionLocalRings

namespace SectionConjecture.Standard.GoodReductionDescent

/-- Raw units extend along open immersions. -/
theorem exists_unit_rawMap {Y Z : Scheme.{0}} (j : Y ⟶ Z) [IsOpenImmersion j] (u : Y.Rawˣ) :
    ∃ v : Z.Rawˣ, j.rawMap v.val = u.val := by
  classical
  obtain ⟨t, ht⟩ := j.rawMap_surjective u.val
  let v : Z.Raw := fun x ↦ if x ∈ Set.range j then t x else 1
  have hv : IsUnit v := by
    refine Pi.isUnit_iff.mpr fun x ↦ ?_
    by_cases hx : x ∈ Set.range j
    · obtain ⟨y, rfl⟩ := hx
      have h1 : v (j y) = t (j y) := ite_eq_left (Set.mem_range_self y)
      rw [h1, ← j.isUnit_rawMap, ht]
      exact Pi.isUnit_iff.mp u.isUnit y
    · have h1 : v x = 1 := ite_eq_right hx
      rw [h1]
      exact isUnit_one
  refine ⟨hv.unit, ?_⟩
  rw [← ht]
  funext y
  have h1 : v (j y) = t (j y) := ite_eq_left (Set.mem_range_self y)
  exact congrArg (j.mapOs y) h1

/-- Regular sections of a line bundle on an integral scheme agree if they agree generically. -/
theorem eq_of_genericValue {Z : Scheme.{0}} [IsIntegral Z] {L : Z.Line} {s t : Z.Raw}
    (hs : L.Reg s) (ht : L.Reg t) (h : Z.genericValue s = Z.genericValue t) : s = t := by
  funext x
  apply toFrac_injective x
  rw [← (hs x).fiberValue, h, (ht x).fiberValue]

variable {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {Z : Scheme.{0}} (f : Z ⟶ Spec (.of R)) [Smooth f] [GeometricallyConnected f] [IsIntegral Z]
  [AlgebraicGeometry.IsNoetherian Z]

omit [GeometricallyConnected f] [IsIntegral Z] [AlgebraicGeometry.IsNoetherian Z] in
include f in
theorem isIntegrallyClosed_stalk (x : Z) : IsIntegrallyClosed (Z.Os x) := by
  have := isRegularLocalRing_stalk f x
  have := IsRegularLocalRing.uniqueFactorizationMonoid (Z.Os x)
  infer_instance

/-- The generic point of the special fibre has codimension one. -/
theorem coheight_specialPoint {η : Z} (hη : f η = closedPoint R)
    (hηg : ∀ x, f x = closedPoint R → η ⤳ x) : Order.coheight η = 1 := by
  obtain ⟨x, hx, hc⟩ := LocalRings.exists_codimension_one_in_special_fiber f
  rwa [eq_of_coheight hη hηg hx hc] at hc

/-- **Extension of a line bundle with a section.** -/
theorem exists_extension_line [Z.IsSeparated] {η : Z} (hη : f η = closedPoint R)
    (hηg : ∀ x, f x = closedPoint R → η ⤳ x) {Y : Scheme.{0}} (j : Y ⟶ Z) [IsOpenImmersion j]
    (hj : ∀ x, x ∈ Set.range j ↔ f x ≠ closedPoint R) {N : Y.Line} {t : Y.Raw} (ht : N.Reg t)
    (ht0 : ∃ y, IsUnit (t y)) :
    ∃ (M : Z.Line) (s : Z.Raw), M.Reg s ∧ j.lineMap M = N ∧ j.rawMap s = t ∧ IsUnit (s η) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hreg := isRegularLocalRing_stalk f
  have hnor := isIntegrallyClosed_stalk f
  have hc := coheight_specialPoint f hη hηg
  let p : Z.PrimeDiv := ⟨η, hc⟩
  let r : Z.Raw := f.spCoord ϖ
  have hr : (1 : Z.Line).Reg r := fun x ↦ (f.regAt_spCoord ϖ x).line
  have hru (x) : IsUnit (r x) ↔ f x ≠ closedPoint R :=
    isUnit_spCoord_iff f hϖ.ne_zero hϖ.not_isUnit x
  have : TopologicalSpace.NoetherianSpace Y := j.isOpenEmbedding.isInducing.noetherianSpace
  have : CompactSpace Y := TopologicalSpace.NoetherianSpace.compactSpace _
  have : IsLocallyNoetherian Y := isLocallyNoetherian_of_isOpenImmersion j
  have : AlgebraicGeometry.IsNoetherian Y := {}
  -- an extension of the line bundle
  obtain ⟨M₀, hM₀⟩ : ∃ M₀ : Z.Line, j.lineMap M₀ = N := by
    obtain ⟨c, hc⟩ := j.picMap_surjective hreg (Y.pic N)
    obtain ⟨M, rfl⟩ := Z.pic_surjective c
    rw [Scheme.Hom.picMap_pic, Scheme.pic_eq, isomorphic_iff] at hc
    obtain ⟨u, hu⟩ := hc
    obtain ⟨v, hv⟩ := exists_unit_rawMap j u
    refine ⟨Z.principalLine v * M, ?_⟩
    rw [map_mul, Scheme.Hom.lineMap_principalLine, ← hu]
    congr 2
    exact Units.ext hv
  -- an extension of a multiple of the section
  obtain ⟨t', ht', htt'⟩ := exists_of_reg_pull j (L := M₀) (hM₀ ▸ ht)
  have hrange : (Set.range j) = Z.unitOpen r := by
    ext x
    rw [hj, ← hru]
    exact hr.mem_unitOpen.symm
  rw [hrange] at ht'
  obtain ⟨n, s₁, hs₁, hs₁t, hsu⟩ := (hr.eventually_extend ht').exists
  rw [one_pow, one_mul] at hs₁
  have hj₁ : j.rawMap s₁ = j.rawMap r ^ n * t := by
    rw [← htt', ← map_pow, ← map_mul]
    funext y
    exact congrArg (j.mapOs y) (hs₁t (j y) (by
      change j y ∈ (Z.unitOpen r : Set Z)
      rw [← hrange]
      exact Set.mem_range_self y))
  -- divide by the equation of the special fibre
  obtain ⟨E, c, hE⟩ := exists_cutsPrime hreg p
  have hcu (x : Z) (hx : f x ≠ closedPoint R) : IsUnit (c x) := by
    refine hE.unit x fun h ↦ ?_
    have h1 : f η ⤳ f x := Specializes.map (show η ⤳ x from h) f.continuous
    rw [hη] at h1
    exact hx (h1.antisymm (IsLocalRing.specializes_closedPoint (f x))).eq.symm
  have hrY : IsUnit (j.rawMap r) := Pi.isUnit_iff.mpr fun y ↦
    ((hru (j y)).mpr ((hj _).mp ⟨y, rfl⟩)).map (j.mapOs y)
  have hcY : IsUnit (j.rawMap c) := Pi.isUnit_iff.mpr fun y ↦
    (hcu (j y) ((hj _).mp ⟨y, rfl⟩)).map (j.mapOs y)
  have hs₁0 : s₁ ≠ 0 := by
    rintro rfl
    obtain ⟨y, hy⟩ := ht0
    rw [map_zero] at hj₁
    have h1 : IsUnit ((0 : Y.Raw) y) := by
      rw [hj₁]
      exact ((Pi.isUnit_iff.mp hrY y).pow n).mul hy
    exact not_isUnit_zero (M₀ := Y.Os y) h1
  have hg₁ := hs₁.genericValue_ne_zero hs₁0
  let e := (Ring.ord (Z.Os η) (s₁ η)).toNat
  have hpow {L : Z.Line} {m : Z.functionField} (hm : m ≠ 0) (n : ℕ) :
      (L ^ n).divisor (m ^ n) = n • L.divisor m := by
    induction n with
    | zero => simpa using divisor_one (X := Z)
    | succ n ih => rw [pow_succ, pow_succ, divisor_mul (pow_ne_zero _ hm) hm, ih, succ_nsmul]
  have hdiv : (M₀ / E ^ e).divisor (Z.genericValue s₁ / Z.genericValue c ^ e) =
      M₀.divisor (Z.genericValue s₁) - Finsupp.single p (e : ℤ) := by
    rw [divisor_div hg₁ (pow_ne_zero _ hE.nonzero), hpow hE.nonzero, hE.divisor,
      Finsupp.smul_single, nsmul_one]
  have hnn : 0 ≤ (M₀ / E ^ e).divisor (Z.genericValue s₁ / Z.genericValue c ^ e) := by
    rw [hdiv, sub_nonneg]
    intro q
    by_cases hq : q = p
    · subst hq
      rw [Finsupp.single_eq_same, hs₁.divisor_apply hs₁0]
    · rw [Finsupp.single_eq_of_ne hq]
      exact hs₁.divisor_nonneg hs₁0 q
  obtain ⟨s₂, hs₂, hg₂⟩ := exists_section hnor hnn
  have hg₂0 : Z.genericValue s₂ ≠ 0 := by
    rw [hg₂]
    exact div_ne_zero hg₁ (pow_ne_zero _ hE.nonzero)
  have hs₂0 : s₂ ≠ 0 := fun h ↦ hg₂0 (by rw [h, map_zero])
  have hs₂u : IsUnit (s₂ η) := by
    have h0 : (Ring.ord (Z.Os η) (s₂ η)).toNat = 0 := by
      have h1 := hs₂.divisor_apply hs₂0 p
      rw [hg₂, hdiv, Finsupp.sub_apply, Finsupp.single_eq_same, hs₁.divisor_apply hs₁0,
        sub_self] at h1
      exact_mod_cast h1.symm
    have hd1 : Ring.KrullDimLE 1 (Z.presheaf.stalk η) := krullDimLE_of_coheight_le hc.le
    have : IsNoetherianRing (Z.presheaf.stalk η) := inferInstance
    let a : Z.presheaf.stalk η := s₂ η
    have ha : a ∈ nonZeroDivisors (Z.presheaf.stalk η) :=
      mem_nonZeroDivisors_of_ne_zero ((hs₂.genericValue_ne_zero_iff η).mp hg₂0)
    have h1 : Ring.ord (Z.presheaf.stalk η) a ≠ ⊤ := (Ring.ord_lt_top ha).ne
    have h2 : Module.length (Z.Os η) (Z.Os η ⧸ Ideal.span {s₂ η}) = 0 :=
      (ENat.toNat_eq_zero.mp h0).resolve_right h1
    rwa [Module.length_eq_zero_iff, Ideal.Quotient.subsingleton_iff,
      Ideal.span_singleton_eq_top] at h2
  have hmul : s₂ * c ^ e = s₁ := by
    refine eq_of_genericValue (L := M₀) ?_ hs₁ ?_
    · have h1 : (M₀ / E ^ e * E ^ e).Reg (s₂ * c ^ e) := hs₂.mul fun x ↦ (hE.reg x).pow e
      rwa [div_mul_cancel] at h1
    · rw [map_mul, map_pow, hg₂, div_mul_cancel₀ _ (pow_ne_zero _ hE.nonzero)]
  -- adjust by a unit on the generic fibre
  obtain ⟨v, hv⟩ := exists_unit_rawMap j (hcY.unit ^ e / hrY.unit ^ n)
  have hEY : j.lineMap E = Y.principalLine hcY.unit :=
    Reg.eq_principalLine (u := hcY.unit) (hE.reg.pull j)
  have hrY1 : j.lineMap 1 = Y.principalLine hrY.unit :=
    Reg.eq_principalLine (u := hrY.unit) (hr.pull j)
  have hvm : Units.map (j.rawMap : Z.Raw →* Y.Raw) v = hcY.unit ^ e / hrY.unit ^ n :=
    Units.ext hv
  refine ⟨Z.principalLine v * (M₀ / E ^ e), v.val * s₂, reg_principalLine_mul.mpr hs₂, ?_, ?_,
    (Pi.isUnit_iff.mp v.isUnit η).mul hs₂u⟩
  · have h1 : j.lineMap (Z.principalLine v) = j.lineMap E ^ e := by
      rw [Scheme.Hom.lineMap_principalLine]
      refine (congrArg Y.principalLine hvm).trans ?_
      rw [map_div, map_pow, map_pow, ← hEY, ← hrY1, map_one, one_pow, div_one]
    rw [map_mul, map_div, h1, map_pow, hM₀, mul_div_cancel]
  · have h2 : j.rawMap s₂ * j.rawMap c ^ e = j.rawMap r ^ n * t := by
      rw [← map_pow, ← map_mul, hmul, hj₁]
    rw [map_mul, hv]
    refine (hrY.pow n).mul_left_cancel ?_
    rw [← h2]
    have h3 : j.rawMap r ^ n * (hcY.unit ^ e / hrY.unit ^ n : Y.Rawˣ).val = j.rawMap c ^ e := by
      have h4 : (hrY.unit ^ n * (hcY.unit ^ e / hrY.unit ^ n)).val = (hcY.unit ^ e).val :=
        congrArg Units.val (mul_div_cancel (hrY.unit ^ n) (hcY.unit ^ e))
      rwa [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, IsUnit.unit_spec,
        IsUnit.unit_spec] at h4
    rw [← mul_assoc, h3, mul_comm]

/-- **Algebraic Hartogs.** On a normal locally noetherian integral scheme, functions extend from an
open subscheme that contains all points of codimension one. -/
theorem surjective_appTop {X W : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X]
    (hnor : ∀ x, IsIntegrallyClosed (X.Os x)) (i : W ⟶ X) [IsOpenImmersion i]
    (h : ∀ x : X, Order.coheight x = 1 → x ∈ Set.range i) : Function.Surjective i.appTop := by
  intro a
  let t : W.Raw := fun y ↦ W.germOs ⊤ y trivial a
  have ht : (i.lineMap 1).Reg t := by
    rw [map_one]
    exact fun x ↦ Scheme.RegAt.line ⟨⊤, trivial, a, fun y _ ↦ rfl⟩
  obtain ⟨s, hs, hst⟩ := exists_of_reg_pull i ht
  obtain ⟨v, hv, hvg⟩ := exists_section_of_fiber (L := 1) (fun x ↦
      (inferInstance : IsNoetherianRing (X.presheaf.stalk x))) hnor (X.genericValue s)
    (fun x hx ↦ by
      have hr := h x (WithBot.coe_injective <| (ringKrullDim_stalk_eq_coheight x).symm.trans
        (IsDiscreteValuationRing.ringKrullDim_eq_one (R := X.Os x)))
      exact ⟨s x, (hs hr).fiberValue.symm⟩)
  obtain ⟨b, hb⟩ := Scheme.RegOn.exists_section (U := ⊤) (s := v) fun x _ ↦
    X.regAt_𝒪.mp (LineBundle.one_regAt.mp (hv x))
  refine ⟨b, W.germOs_ext fun y _ ↦ ?_⟩
  have h1 : v (i y) = s (i y) := by
    apply toFrac_injective (i y)
    rw [← (hv (i y)).fiberValue, hvg, (hs (Set.mem_range_self y)).fiberValue]
  have h2 : i.mapOs y (X.germOs ⊤ (i y) trivial b) = W.germOs ⊤ y trivial (i.appTop b) :=
    i.mapOs_germOs ..
  refine h2.symm.trans ?_
  exact (congrArg (i.mapOs y) ((hb (i y) trivial).trans h1)).trans (congrFun hst y)

/-- Maps to affine schemes extend from an open subscheme that contains all points of codimension
one. -/
theorem exists_hom_affine {X W V : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X]
    (hnor : ∀ x, IsIntegrallyClosed (X.Os x)) (i : W ⟶ X) [IsOpenImmersion i] [Nonempty W]
    (h : ∀ x : X, Order.coheight x = 1 → x ∈ Set.range i) [IsAffine V] (g : W ⟶ V) :
    ∃ g' : X ⟶ V, i ≫ g' = g := by
  have : IsDominant i := ⟨i.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
  have := IsSchemeTheoreticallyDominant.of_isDominant i
  have hinj : Function.Injective i.appTop := i.app_injective ⊤
  let e := RingEquiv.ofBijective i.appTop.hom ⟨hinj, surjective_appTop hnor i h⟩
  let φ : Γ(V, ⊤) ⟶ Γ(X, ⊤) := g.appTop ≫ CommRingCat.ofHom e.symm.toRingHom
  refine ⟨X.toSpecΓ ≫ Spec.map φ ≫ V.isoSpec.inv, ?_⟩
  have h1 : φ ≫ i.appTop = g.appTop := by
    ext x
    exact e.apply_symm_apply _
  rw [← cancel_mono V.isoSpec.hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have h2 : i ≫ X.toSpecΓ = W.toSpecΓ ≫ Spec.map i.appTop := Scheme.toSpecΓ_naturality i
  rw [reassoc_of% h2, ← Spec.map_comp, h1]
  exact (Scheme.toSpecΓ_naturality g).symm

/-- On a normal separated locally noetherian integral scheme, an open subset all of whose points of
codimension one lie in the affine open subset `V` is contained in `V`. -/
theorem le_of_codim {Z : Scheme.{0}} [IsIntegral Z] [IsLocallyNoetherian Z] [Z.IsSeparated]
    (hnor : ∀ x, IsIntegrallyClosed (Z.Os x)) {U V : Z.Opens} (hV : IsAffineOpen V)
    (hV0 : (V : Set Z).Nonempty) (h : ∀ x ∈ U, Order.coheight x = 1 → x ∈ V) : U ≤ V := by
  intro z hz
  have hU0 : Nonempty U := ⟨⟨z, hz⟩⟩
  have : IsAffine V := hV
  let W := U ⊓ V
  have hW0 : Nonempty W := by
    obtain ⟨w, hw⟩ := nonempty_preirreducible_inter U.isOpen V.isOpen ⟨z, hz⟩ hV0
    exact ⟨⟨w, hw⟩⟩
  let i : (W : Scheme) ⟶ U := Z.homOfLE inf_le_left
  have hi : i ≫ U.ι = W.ι := Z.homOfLE_ι _
  obtain ⟨g, hg⟩ := exists_hom_affine (X := U) (fun x ↦ by
      have := hnor (U.ι x)
      exact IsIntegrallyClosed.of_equiv
        (RingEquiv.ofBijective _ (U.ι.bijective_mapOs_of_flat_mono x))) i (fun x hx ↦ by
      have h1 := h x.1 x.2 (by rwa [← coheight_eq_of_isOpenImmersion U.ι] at hx)
      refine ⟨(⟨x.1, x.2, h1⟩ : W), ?_⟩
      apply U.ι.isOpenEmbedding.injective
      exact congrArg (fun φ : (W : Scheme) ⟶ Z ↦ φ (⟨x.1, x.2, h1⟩ : W)) hi)
    (Z.homOfLE inf_le_right : (W : Scheme) ⟶ V)
  have : IsDominant i := ⟨i.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
  have h2 : g ≫ V.ι = U.ι := by
    apply ext_of_isDominant i
    rw [reassoc_of% hg, hi, Z.homOfLE_ι]
  have h3 : U.ι ⟨z, hz⟩ = z := rfl
  rw [← h3, ← h2]
  exact (g ⟨z, hz⟩).2

end SectionConjecture.Standard.GoodReductionDescent
