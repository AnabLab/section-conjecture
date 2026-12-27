import SectionConjecture.Standard.GoodReductionDescent.Model
import SectionConjecture.Standard.GoodReductionDescent.SectionLattice
import SectionConjecture.Standard.InertiaFieldRing

/-!
# Descent of good reduction from the inertia field

Let `W` be a valuation subring of an algebraic closure `Ω` of `k` lying over a discrete valuation
ring `O` of `k`, and `T` its inertia field. If `A_T` has good reduction over `W ∩ T`, then `A` has
good reduction over `O` (`hasGoodReduction_of_inertiaField`).

The good model of `A_T` carries an ample line bundle which comes from `A` on the generic fibre
(`exists_isAmple_extension`). The sections of a very ample power which extend to the model form a
lattice that is stable under the decomposition group, so it is spanned by sections over `k`
(`exists_sum_of_stable`). These give a projective embedding of the model that is defined over `k` on
the generic fibre, and the closure of `A` in projective space over `O` is a good model
(`hasGoodReduction_of_embedding`).
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry OAI.NumberTheory.Transcendence
open IsLocalRing (closedPoint)
open LineBundle Scheme PSpace

namespace SectionConjecture.Standard.GoodReductionDescent

/-- A projective embedding stays a closed immersion after the coordinates are replaced by a larger
system which spans them. -/
theorem isClosedImmersion_of_coords {R : Type} [CommRing R] {Z : Scheme.{0}} (f : Z ⟶ Sp R)
    [IsProper f] {I J : Type} [Finite J] {g₀ : Z ⟶ PSpace I} [Mono (prod.lift f g₀)]
    {t : I → Z.Raw} (ht : HasCoords g₀ t) {g : Z ⟶ PSpace J} {v : J → Z.Raw} (hv : HasCoords g v)
    (n : I → ℕ) (a : ∀ i, Fin (n i) → R) (slot : ∀ i, Fin (n i) → J)
    (h : ∀ i, t i = ∑ l, f.spCoord (a i l) * v (slot i l)) :
    IsClosedImmersion (prod.lift f g) := by
  have : Mono (prod.lift f g) := by
    refine ⟨fun {Y} x y hxy ↦ ?_⟩
    have p : x ≫ f = y ≫ f := by simpa only [Category.assoc, prod.lift_fst] using hxy =≫ prod.fst
    have q : x ≫ g = y ≫ g := by simpa only [Category.assoc, prod.lift_snd] using hxy =≫ prod.snd
    obtain ⟨u, hu⟩ := ((hv.comp x).eq_iff (hv.comp y)).mp q
    have r : x ≫ g₀ = y ≫ g₀ := by
      refine ((ht.comp x).eq_iff (ht.comp y)).mpr ⟨u, fun i ↦ ?_⟩
      rw [h, map_sum, Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [map_mul, mul_left_comm, hu, map_mul, ← Scheme.Hom.comp_spCoord, p,
        Scheme.Hom.comp_spCoord]
    rw [← cancel_mono (prod.lift f g₀), prod.comp_lift, prod.comp_lift, p, r]
  have := isSeparated_prod_fst (Sp R) (PSpace J)
  have : IsProper (prod.lift f g) := by
    have : IsProper (prod.lift f g ≫ prod.fst) := by rwa [prod.lift_fst]
    exact IsProper.of_comp _ prod.fst
  exact (IsClosedImmersion.iff_isProper_and_mono _).mpr ⟨‹_›, ‹_›⟩

/-- Sections of a line bundle on an integral scheme agree if they agree on a nonempty open
subscheme. -/
theorem eq_of_rawMap_eq {Y Z : Scheme.{0}} [IsIntegral Z] [IsIntegral Y] (j : Y ⟶ Z)
    [IsOpenImmersion j] {M : Z.Line} {a b : Z.Raw} (ha : M.Reg a) (hb : M.Reg b)
    (h : j.rawMap a = j.rawMap b) : a = b := by
  refine eq_of_genericValue ha hb ?_
  have hg : j (genericPoint Y) = genericPoint Z := genericPoint_eq_of_isOpenImmersion j
  change a (genericPoint Z) = b (genericPoint Z)
  rw [← hg]
  exact (j.bijective_mapOs_of_flat_mono (genericPoint Y)).injective (congrFun h _)

/-- A multiple of a section over the generic fibre by a power of a given nonzero element of the
maximal ideal extends. -/
theorem exists_extension_smul {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {Z : Scheme.{0}} (f : Z ⟶ Spec (.of R)) [CompactSpace Z] [QuasiSeparatedSpace Z]
    {Y : Scheme.{0}} (j : Y ⟶ Z) [IsOpenImmersion j]
    (hj : ∀ x, x ∈ Set.range j ↔ f x ≠ closedPoint R) {M : Z.Line} {τ : Y.Raw}
    (hτ : (j.lineMap M).Reg τ) {ϖ : R} (hϖ0 : ϖ ≠ 0) (hϖ : ¬IsUnit ϖ) :
    ∃ (n : ℕ) (τ' : Z.Raw), M.Reg τ' ∧ j.rawMap τ' = j.rawMap (f.spCoord ϖ) ^ n * τ := by
  let r : Z.Raw := f.spCoord ϖ
  have hr : (1 : Z.Line).Reg r := fun x ↦ (f.regAt_spCoord ϖ x).line
  obtain ⟨t, ht, rfl⟩ := exists_of_reg_pull j hτ
  have hrange : (Set.range j) = Z.unitOpen r := by
    ext x
    rw [hj, ← isUnit_spCoord_iff f hϖ0 hϖ]
    exact hr.mem_unitOpen.symm
  rw [hrange] at ht
  obtain ⟨n, s, hs, hst, -⟩ := (hr.eventually_extend ht).exists
  rw [one_pow, one_mul] at hs
  refine ⟨n, s, hs, ?_⟩
  rw [← map_pow, ← map_mul]
  funext y
  exact congrArg (j.mapOs y) (hst (j y) (by
    change j y ∈ (Z.unitOpen r : Set Z)
    rw [← hrange]
    exact Set.mem_range_self y))

variable {k : Type} [Field k]

theorem genericInclusion_hom {T : Type} [Field T] {R : ValuationSubring T} {B : SAV.AbVar T}
    (𝒵 : B.GoodModel R) : genericInclusion 𝒵 ≫ 𝒵.sch.hom =
      B.sch.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R T)) := by
  have h : 𝒵.generic.inv.left ≫ pullback.snd 𝒵.sch.hom _ = B.sch.hom := Over.w 𝒵.generic.inv
  rw [Category.assoc, pullback.condition, reassoc_of% h]

/-- **Descent of good reduction from the inertia field.** -/
theorem hasGoodReduction_of_inertiaField (O : ValuationSubring k) [IsDiscreteValuationRing O]
    {Ω : Type} [Field Ω] [Algebra k Ω] [IsAlgClosure k Ω] (W : ValuationSubring Ω)
    (hW : W.comap (algebraMap k Ω) = O) (A : SAV.AbVar k) {T : IntermediateField k Ω}
    (hT : T = inertiaField k W) {R : ValuationSubring T} (hR : W.comap (algebraMap T Ω) = R)
    (h : (A.baseChange T).HasGoodReduction R) : A.HasGoodReduction O := by
  have : IsDiscreteValuationRing (W.comap (algebraMap k Ω)) := by rwa [hW]
  have hsh : IsDiscreteValuationRing R ∧ HenselianLocalRing R ∧
      IsSepClosed (IsLocalRing.ResidueField R) := by
    subst hT hR
    exact ⟨Standard.isDiscreteValuationRing_inertiaField (k := k) W,
      Standard.henselianLocalRing_inertiaField (k := k) W⟩
  obtain ⟨_, _, _⟩ := hsh
  have hRO : R.comap (algebraMap k T) = O := by
    rw [← hW, ← hR, ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq]
  obtain ⟨𝒵⟩ := h
  have := isNoetherian_model 𝒵
  have := isIntegral_model 𝒵
  have := isSeparated_model 𝒵
  have := (A.baseChange T).integral
  have : IsIntegral (A.baseChange T).sch.left :=
    GeometricallyIntegral.isIntegral_of_subsingleton (A.baseChange T).sch.hom
  have := A.proper
  have : CompactSpace A.sch.left := QuasiCompact.compactSpace_of_compactSpace A.sch.hom
  have : QuasiSeparatedSpace A.sch.left := by
    have : A.sch.left.IsSeparated := ⟨by
      rw [← terminal.comp_from A.sch.hom]
      infer_instance⟩
    infer_instance
  let j := genericInclusion 𝒵
  let q := proj A T
  obtain ⟨η, hη, hηg⟩ := exists_specialPoint 𝒵.sch.hom
  obtain ⟨L, s, M, s', hs, hs', hample, hsη, hM, hss⟩ := exists_isAmple_extension 𝒵 hη hηg
  -- pass to a very ample power
  obtain ⟨d, hd, I, _, g₀, himm, hiso⟩ := hample.exists_isVeryAmple 𝒵.sch.hom
  obtain ⟨u, hu⟩ := isomorphic_iff.mp hiso
  have hgen := (generates_pull_X g₀).scale u
  rw [hu] at hgen
  let t : I → 𝒵.sch.left.Raw := fun i ↦ u.val * g₀.rawMap (X i)
  have ht : HasCoords g₀ t := ⟨u, fun i ↦ rfl⟩
  have hMd : j.lineMap (M ^ d) = q.lineMap (L ^ d) := by rw [map_pow, map_pow, hM]
  have hsd : j.rawMap (s' ^ d) = q.rawMap (s ^ d) := by rw [map_pow, map_pow, hss]
  -- the lattice of the sections which extend
  let E : AddSubgroup (A.baseChange T).sch.left.Raw :=
    { carrier := {τ | ∃ τ', (M ^ d).Reg τ' ∧ j.rawMap τ' = τ}
      add_mem' := by
        rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
        exact ⟨a + b, ha.add hb, map_add _ _ _⟩
      zero_mem' := ⟨0, reg_zero _, map_zero _⟩
      neg_mem' := by
        rintro _ ⟨a, ha, rfl⟩
        exact ⟨-a, ha.neg, map_neg _ _⟩ }
  have hjc (r : R) : j.rawMap (𝒵.sch.hom.spCoord r) =
      (A.baseChange T).sch.hom.spCoord (r : T) := by
    rw [← Scheme.Hom.comp_spCoord, genericInclusion_hom]
    exact spCoord_comp_map (A := R) (B := T) _ (algebraMap R T) r
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hϖR : algebraMap k T ϖ ∈ R := ((SetLike.ext_iff.mp hRO) (ϖ : k)).mpr ϖ.2
  let ϖ' : R := ⟨algebraMap k T ϖ, hϖR⟩
  have hϖ0 : (ϖ : k) ≠ 0 := fun h ↦ hϖ.ne_zero (Subtype.ext h)
  have hϖ'0 : ϖ' ≠ 0 := fun h ↦ hϖ0 ((map_eq_zero _).mp (congrArg Subtype.val h))
  have hϖ' : ¬IsUnit ϖ' := by
    rintro hunit
    obtain ⟨c, hc⟩ := isUnit_iff_exists_inv.mp hunit
    have hc' : algebraMap k T ϖ * (c : T) = 1 := congrArg Subtype.val hc
    have h1 : (ϖ : k)⁻¹ ∈ O := by
      refine ((SetLike.ext_iff.mp hRO) (ϖ : k)⁻¹).mp ?_
      change algebraMap k T (ϖ : k)⁻¹ ∈ R
      rw [map_inv₀, inv_eq_of_mul_eq_one_right hc']
      exact c.2
    refine hϖ.not_isUnit (isUnit_iff_exists_inv.mpr ⟨⟨_, h1⟩, Subtype.ext ?_⟩)
    exact mul_inv_cancel₀ hϖ0
  have key (i : I) := exists_sum_of_stable W hT hR isPullback_proj (L ^ d) (twist A) twist_proj
    twist_hom E (by
      rintro r _ ⟨(a : 𝒵.sch.left.Raw), ha, rfl⟩
      refine ⟨𝒵.sch.hom.spCoord r * a, ha.left_mul' fun x ↦ 𝒵.sch.hom.regAt_spCoord r x, ?_⟩
      rw [map_mul, hjc])
    (fun σ hσ τ hτ ↦ exists_extension_twist 𝒵 hη hηg (hs'.pow d) (hsη.pow d) hMd hsd σ hσ hτ)
    (fun m hm ↦ by
      obtain ⟨n, τ', hτ', h1⟩ := exists_extension_smul 𝒵.sch.hom j (mem_range_genericInclusion 𝒵)
        (hMd ▸ hm.pull q) hϖ'0 hϖ'
      refine ⟨(ϖ : k) ^ n, pow_ne_zero _ hϖ0, τ', hτ', ?_⟩
      rw [h1, map_mul, hjc, rawMap_spCoord isPullback_proj, map_pow, map_pow])
    (g := j.rawMap (t i)) (hMd ▸ (hgen.reg i).pull j) ⟨t i, hgen.reg i, rfl⟩
  choose n a m hm hmE hsum using key
  choose m' hm' hmm using fun i l ↦ hmE i l
  let J := Σ i, Fin (n i)
  let v : J → 𝒵.sch.left.Raw := fun x ↦ m' x.1 x.2
  let w : J → A.sch.left.Raw := fun x ↦ m x.1 x.2
  have hvw (x : J) : j.rawMap (v x) = q.rawMap (w x) := hmm x.1 x.2
  have htv (i : I) : t i = ∑ l, 𝒵.sch.hom.spCoord (a i l) * v ⟨i, l⟩ := by
    refine eq_of_rawMap_eq j (hgen.reg i) (reg_sum fun l _ ↦
      (hm' i l).left_mul' fun x ↦ 𝒵.sch.hom.regAt_spCoord _ x) ?_
    rw [hsum i, map_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_mul, hjc]
    exact congrArg _ (hmm i l).symm
  have hv : (M ^ d).Generates v := by
    refine ⟨fun x ↦ hm' x.1 x.2, fun z ↦ ?_⟩
    obtain ⟨i, hi⟩ := hgen.exists_isUnit z
    have hi : IsUnit (t i z) := hi
    rw [htv, Finset.sum_apply] at hi
    obtain ⟨l, -, hl⟩ := IsLocalRing.exists_of_isUnit_sum hi
    exact ⟨⟨i, l⟩, (IsUnit.mul_iff.mp hl).2⟩
  have hw : (L ^ d).Generates w := by
    refine ⟨fun x ↦ hm x.1 x.2, fun z ↦ ?_⟩
    obtain ⟨y, rfl⟩ := q.surjective z
    obtain ⟨x, hx⟩ := hv.exists_isUnit (j y)
    refine ⟨x, (q.isUnit_rawMap (w x) y).mp ?_⟩
    rw [← hvw]
    exact (j.isUnit_rawMap (v x) y).mpr hx
  obtain ⟨g', hg'⟩ := PSpace.exists_hom hv
  obtain ⟨g, hg⟩ := PSpace.exists_hom hw
  have := isClosedImmersion_of_coords 𝒵.sch.hom ht hg' n a (fun i l ↦ ⟨i, l⟩) htv
  refine hasGoodReduction_of_embedding hRO 𝒵 g g' ?_
  refine ((hg'.comp j).eq_iff (hg.comp q)).mpr ⟨1, fun x ↦ ?_⟩
  rw [Units.val_one, one_mul]
  exact hvw x

end SectionConjecture.Standard.GoodReductionDescent
