import SectionConjecture.Standard.GoodReductionDescent.Embed
import SectionConjecture.Standard.GoodReductionDescent.FrobeniusTwist
import Mathlib.FieldTheory.PurelyInseparable.Exponent

/-!
# Descent of good reduction along a purely inseparable extension
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry OAI.NumberTheory.Transcendence
open IsLocalRing (closedPoint)
open scoped CategoryTheory.Obj
open LineBundle Scheme PSpace

namespace SectionConjecture.Standard.GoodReductionDescent

/-- A valuation ring dominated by a discrete valuation ring of a larger field is a discrete
valuation ring, unless it is a field. -/
theorem isDiscreteValuationRing_of_comap {F K : Type} [Field F] [Field K] (φ : F →+* K)
    (R : ValuationSubring K) [IsDiscreteValuationRing R] {O : ValuationSubring F}
    (hO : R.comap φ = O) {a : O} (ha0 : a ≠ 0) (ha : ¬IsUnit a) : IsDiscreteValuationRing O := by
  have hmem (x : F) : φ x ∈ R ↔ x ∈ O := SetLike.ext_iff.mp hO x
  let i : O →+* R := SmoothProjCurve.GoodModel.comapRingHom φ hO
  have hi (x : O) : ((i x : R) : K) = φ x := rfl
  have key (I : Ideal O) : (I.map i).comap i = I := by
    refine le_antisymm (fun x hx ↦ ?_) Ideal.le_comap_map
    have h : ∀ z ∈ I.map i, ∃ y ∈ I, ∃ r : R, z = r * i y := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨y, hy, rfl⟩ := hz
        exact ⟨y, hy, 1, (one_mul _).symm⟩
      | zero => exact ⟨0, I.zero_mem, 0, by simp⟩
      | add z z' _ _ h h' =>
        obtain ⟨y, hy, r, rfl⟩ := h
        obtain ⟨y', hy', r', rfl⟩ := h'
        obtain ⟨c, hc | hc⟩ := ValuationRing.cond y y'
        · exact ⟨y, hy, r + r' * i c, by rw [← hc, map_mul]; ring⟩
        · exact ⟨y', hy', r' + r * i c, by rw [← hc, map_mul]; ring⟩
      | smul s z _ h =>
        obtain ⟨y, hy, r, rfl⟩ := h
        exact ⟨y, hy, s * r, by rw [smul_eq_mul, mul_assoc]⟩
    obtain ⟨y, hy, r, hr⟩ := h _ hx
    have hr' : φ x = r * φ y := congrArg Subtype.val hr
    by_cases hy0 : (y : F) = 0
    · rw [hy0, map_zero, mul_zero, map_eq_zero] at hr'
      rw [show x = 0 from Subtype.ext hr']
      exact I.zero_mem
    · have hq : (x : F) / y ∈ O := by
        rw [← hmem, map_div₀, hr', mul_div_cancel_right₀ _ ((map_ne_zero φ).mpr hy0)]
        exact r.2
      rw [show x = ⟨_, hq⟩ * y from Subtype.ext (div_mul_cancel₀ _ hy0).symm]
      exact I.mul_mem_left _ hy
  have hmono : StrictMono (Ideal.map i) :=
    Monotone.strictMono_of_injective (fun _ _ h ↦ Ideal.map_mono h)
      (Function.LeftInverse.injective key)
  have : IsNoetherianRing O := _root_.isNoetherian_iff.mpr hmono.wellFoundedGT
  have hf : ¬IsField O := fun h ↦ ha (isUnit_iff_exists_inv.mpr (h.mul_inv_cancel ha0))
  exact ((IsDiscreteValuationRing.TFAE O hf).out 1 2 rfl rfl).mpr inferInstance

variable {F : Type} [Field F]

/-- A good model over a purely inseparable extension descends to a finite subextension. -/
theorem exists_finite_hasGoodReduction {K : Type} [Field K] [Algebra F K]
    [Algebra.IsAlgebraic F K] (R : ValuationSubring K) [IsDiscreteValuationRing R]
    [HenselianLocalRing R] [IsSepClosed (IsLocalRing.ResidueField R)] {O : ValuationSubring F}
    [IsDiscreteValuationRing O] (hO : R.comap (algebraMap F K) = O) (A : SAV.AbVar F)
    (h : (A.baseChange K).HasGoodReduction R) :
    ∃ E : IntermediateField F K, FiniteDimensional F E ∧
      (A.baseChange E).HasGoodReduction (R.comap (algebraMap E K)) := by
  obtain ⟨𝒵⟩ := h
  have := isNoetherian_model 𝒵
  have := isIntegral_model 𝒵
  have := isSeparated_model 𝒵
  have := A.proper
  have : CompactSpace A.sch.left := QuasiCompact.compactSpace_of_compactSpace A.sch.hom
  have : QuasiSeparatedSpace A.sch.left := by
    have : A.sch.left.IsSeparated := ⟨by
      rw [← terminal.comp_from A.sch.hom]
      infer_instance⟩
    infer_instance
  let j := genericInclusion 𝒵
  let q := proj A K
  obtain ⟨η, hη, hηg⟩ := exists_specialPoint 𝒵.sch.hom
  obtain ⟨L, s, M, s', hs, hs', hample, hsη, hM, hss⟩ := exists_isAmple_extension 𝒵 hη hηg
  obtain ⟨d, hd, I, _, g₀, himm, hiso⟩ := hample.exists_isVeryAmple 𝒵.sch.hom
  obtain ⟨u, hu⟩ := isomorphic_iff.mp hiso
  have hgen := (generates_pull_X g₀).scale u
  rw [hu] at hgen
  let t : I → 𝒵.sch.left.Raw := fun i ↦ u.val * g₀.rawMap (X i)
  have ht : HasCoords g₀ t := ⟨u, fun i ↦ rfl⟩
  have hMd : j.lineMap (M ^ d) = q.lineMap (L ^ d) := by rw [map_pow, map_pow, hM]
  have key (i : I) := OAI.AlgebraicGeometry.FunctionFieldBSD.Neron.section_expansion
    (L := L ^ d) (isPullback_proj (A := A) (T := K)) (g := j.rawMap (t i))
    (hMd ▸ (hgen.reg i).pull j)
  choose J hJ m a hm hsum using key
  let S : Set K := Set.range fun x : Σ i, J i ↦ a x.1 x.2
  have hS : S.Finite := Set.finite_range _
  let E := IntermediateField.adjoin F S
  have hE : FiniteDimensional F E := by
    have := hS.to_subtype
    exact IntermediateField.finiteDimensional_adjoin fun x _ ↦ Algebra.IsIntegral.isIntegral x
  let b (i : I) (l : J i) : E := ⟨a i l, IntermediateField.subset_adjoin F S ⟨⟨i, l⟩, rfl⟩⟩
  refine ⟨E, hE, ?_⟩
  have hRE : (R.comap (algebraMap E K)).comap (algebraMap F E) = O := by
    rw [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq, hO]
  have : IsDiscreteValuationRing (R.comap (algebraMap E K)) := by
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
    let i := SmoothProjCurve.GoodModel.comapRingHom (algebraMap F E) hRE
    have := SAVGoodModel.isLocalHom_comapRingHom (algebraMap F E) hRE
    refine isDiscreteValuationRing_of_comap (algebraMap E K) R rfl (a := i ϖ) (fun h ↦ ?_)
      (fun h ↦ hϖ.not_isUnit (isUnit_of_map_unit i ϖ h))
    exact hϖ.ne_zero (Subtype.ext ((map_eq_zero (algebraMap F E)).mp (congrArg Subtype.val h)))
  -- the good model as a model of the iterated base change
  let B := A.baseChange E
  have htower : (algebraMap E K).comp (algebraMap F E) = algebraMap F K :=
    (IsScalarTower.algebraMap_eq F E K).symm
  let e : Mon.mk (A.baseChange K).sch ≅ Mon.mk (B.baseChange K).sch :=
    (twistByComp (algebraMap F E) (algebraMap E K) (algebraMap F K) htower A).symm
  let e' : (A.baseChange K).sch ≅ (B.baseChange K).sch := (Mon.forget _).mapIso e
  have he' : IsMonHom e'.hom := e.hom.isMonHom_hom
  let 𝒵' : (B.baseChange K).GoodModel R :=
    { sch := 𝒵.sch
      generic := 𝒵.generic ≪≫ e'
      isMonHom_generic := inferInstanceAs (IsMonHom (𝒵.generic.hom ≫ e'.hom)) }
  have hproj : e'.inv.left ≫ proj A K = proj B K ≫ proj A E :=
    twistByComp_fst (algebraMap F E) (algebraMap E K) (algebraMap F K) htower A
  let w (i : I) : B.sch.left.Raw := ∑ l, B.sch.hom.spCoord (b i l) * (proj A E).rawMap (m i l)
  have hw (i : I) : (proj B K).rawMap (w i) = e'.inv.left.rawMap (j.rawMap (t i)) := by
    rw [← hsum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_mul, map_mul, rawMap_rawMap, rawMap_rawMap, hproj, rawMap_spCoord isPullback_proj,
      ← Scheme.Hom.comp_spCoord]
    exact congrArg (fun f ↦ Scheme.Hom.spCoord f (a i l) * _) (Over.w e'.inv).symm
  have hwgen : ((proj A E).lineMap (L ^ d)).Generates w := by
    refine ⟨fun i ↦ reg_sum fun l _ ↦ ((hm i l).pull _).left_mul' fun x ↦
      B.sch.hom.regAt_spCoord _ x, fun z ↦ ?_⟩
    obtain ⟨y, rfl⟩ := (proj B K).surjective z
    obtain ⟨i, hi⟩ := hgen.exists_isUnit (j (e'.inv.left y))
    refine ⟨i, ((proj B K).isUnit_rawMap (w i) y).mp ?_⟩
    rw [hw]
    exact (e'.inv.left.isUnit_rawMap _ y).mpr ((j.isUnit_rawMap (t i) _).mpr hi)
  obtain ⟨g, hg⟩ := PSpace.exists_hom hwgen
  have : IsClosedImmersion (prod.lift 𝒵.sch.hom g₀) :=
    isClosedImmersion_of_coords 𝒵.sch.hom ht ht (fun _ ↦ 1) (fun _ _ ↦ 1) (fun i _ ↦ i)
      fun i ↦ by simp
  refine hasGoodReduction_of_embedding rfl 𝒵' g g₀ ?_
  have h1 : 𝒵'.generic.inv.left ≫ pullback.fst 𝒵'.sch.hom _ = e'.inv.left ≫ j :=
    Category.assoc _ _ _
  rw [h1]
  refine ((ht.comp (e'.inv.left ≫ j)).eq_iff (hg.comp (proj B K))).mpr ⟨1, fun i ↦ ?_⟩
  rw [Units.val_one, one_mul, hw]
  exact (rawMap_rawMap _ _ _).symm

/-- **Descent of good reduction along a purely inseparable extension.** -/
theorem hasGoodReduction_of_isPurelyInseparable {K : Type} [Field K] [Algebra F K]
    [IsPurelyInseparable F K] (R : ValuationSubring K) [IsDiscreteValuationRing R]
    [HenselianLocalRing R] [IsSepClosed (IsLocalRing.ResidueField R)] {O : ValuationSubring F}
    [IsDiscreteValuationRing O] (hO : R.comap (algebraMap F K) = O) (A : SAV.AbVar F)
    (h : (A.baseChange K).HasGoodReduction R) : A.HasGoodReduction O := by
  obtain ⟨E, _, hE⟩ := exists_finite_hasGoodReduction R hO A h
  have : IsPurelyInseparable F E := IsPurelyInseparable.tower_bot F E K
  obtain ⟨p, _⟩ := ExpChar.exists F
  let n := IsPurelyInseparable.exponent F E
  let φ : E →+* F := IsPurelyInseparable.iterateFrobenius F E p (n := n) le_rfl
  have hφ (x : E) : algebraMap F E (φ x) = x ^ p ^ n :=
    IsPurelyInseparable.algebraMap_iterateFrobenius F p le_rfl x
  have hp : p ≠ 0 := (expChar_pos F p).ne'
  have hφR : O.comap φ = R.comap (algebraMap E K) := by
    ext x
    rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap, ← hO, ValuationSubring.mem_comap,
      IsScalarTower.algebraMap_apply F E K, hφ, map_pow, ← ValuationSubring.valuation_le_one_iff,
      ← ValuationSubring.valuation_le_one_iff, map_pow,
      pow_le_one_iff (pow_ne_zero n hp)]
  have hcomp : φ.comp (algebraMap F E) = iterateFrobenius F p n := RingHom.ext fun x ↦
    (algebraMap F E).injective (by rw [RingHom.comp_apply, hφ, iterateFrobenius_def, map_pow])
  have hA : (twistBy (iterateFrobenius F p n) A).HasGoodReduction O :=
    hasGoodReduction_twistBy φ hφR hE (twistByComp (algebraMap F E) φ _ hcomp A)
  rcases ‹ExpChar F p› with _ | ⟨hp⟩
  · have hid : iterateFrobenius F 1 n = RingHom.id F := RingHom.ext fun x ↦ by
      rw [iterateFrobenius_def, one_pow, pow_one, RingHom.id_apply]
    rw [hid] at hA
    exact hasGoodReduction_twistBy (RingHom.id F) (ValuationSubring.ext _ _ fun x ↦ Iff.rfl) hA
      (twistByComp _ _ (RingHom.id F) (by simp) A ≪≫ twistByIdIso A)
  · exact hasGoodReduction_of_twistBy_pow O p hp n A _ (iterateFrobenius_def p n) hA

end SectionConjecture.Standard.GoodReductionDescent
