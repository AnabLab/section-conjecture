import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Ideal.UFD
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.LocalRing.Quotient
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
import Mathlib.RingTheory.Valuation.ValuationSubring
import OAI.NumberTheory.Transcendence.Geo.Smooth.PD

/-!
# The blowup chart selected by a valuation on a regular surface

Choose parameters in valuation order, identify the exceptional line and
prove regularity at its closed points. Localization at the center preserves
the fraction field.
-/

namespace SectionConjecture.SectionExtension

open IsLocalRing Polynomial
open scoped ENat nonZeroDivisors

universe u

section Parameters

variable {R : Type u} [CommRing R] [IsRegularLocalRing R]

private theorem generators_properties (hd : ringKrullDim R = 2)
    {x y : R} (hm : maximalIdeal R = Ideal.span ({x, y} : Set R)) :
    x ∈ maximalIdeal R ∧ x ∉ (maximalIdeal R) ^ 2 ∧ y ∉ Ideal.span {x} := by
  have hno (a : R) (h : maximalIdeal R = Ideal.span {a}) : False := by
    have := Submodule.spanFinrank_span_le_ncard_of_finite (R := R) (Set.finite_singleton a)
    have hle : IsLocalRing.embeddingDim R ≤ 1 := by
      rw [embeddingDim_eq_spanFinrank, h]
      simpa using this
    rw [IsRegularLocalRing.dim_eq] at hd
    have htwo : IsLocalRing.embeddingDim R = 2 := by exact_mod_cast hd
    omega
  have hx : x ∈ maximalIdeal R := hm.symm ▸ Ideal.subset_span (by simp)
  have hy : y ∈ maximalIdeal R := hm.symm ▸ Ideal.subset_span (by simp)
  refine ⟨hx, fun h ↦ hno y ?_, fun h ↦ hno x ?_⟩
  · refine le_antisymm ?_ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hy))
    refine Submodule.le_of_le_smul_of_le_jacobson_bot
      (maximalIdeal R).fg_of_isNoetherianRing (jacobson_eq_maximalIdeal _ bot_ne_top).ge ?_
    conv_lhs => rw [hm]
    apply Ideal.span_le.mpr
    rw [Set.pair_subset_iff]
    rw [sq] at h
    exact ⟨Submodule.mem_sup_right h, Submodule.mem_sup_left (Ideal.subset_span (by simp))⟩
  · refine le_antisymm ?_ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx))
    rw [hm]
    exact Ideal.span_le.mpr (Set.pair_subset (Ideal.subset_span (by simp)) h)

/-- Orient a regular system of parameters so that the valuation chooses the chart
where the second parameter is divisible by the first. -/
theorem exists_oriented_parameters (hd : ringKrullDim R = 2)
    {V : Type u} [CommRing V] [IsDomain V] [ValuationRing V] (i : R →+* V) :
    ∃ (x y : R) (z : V), x ∈ maximalIdeal R ∧ x ∉ (maximalIdeal R) ^ 2 ∧
      y ∉ Ideal.span {x} ∧ maximalIdeal R = Ideal.span ({x,y} : Set R) ∧ i x * z = i y := by
  classical
  obtain ⟨s, hs, he⟩ :=
    Submodule.FG.exists_span_finset_card_eq_spanFinrank (maximalIdeal R).fg_of_isNoetherianRing
  rw [IsRegularLocalRing.dim_eq, embeddingDim_eq_spanFinrank, ← hs] at hd
  obtain ⟨x, y, -, rfl⟩ := Finset.card_eq_two.mp (show s.card = 2 by exact_mod_cast hd)
  rw [Finset.coe_insert, Finset.coe_singleton] at he
  have hdim : ringKrullDim R = 2 := by
    rw [IsRegularLocalRing.dim_eq, embeddingDim_eq_spanFinrank, ← hs]
    exact hd
  rcases ValuationRing.dvd_total (i x) (i y) with ⟨z, hz⟩ | ⟨z, hz⟩
  · obtain ⟨hx, hx', hy⟩ := generators_properties hdim he.symm
    exact ⟨x, y, z, hx, hx', hy, he.symm, hz.symm⟩
  · rw [Set.pair_comm] at he
    obtain ⟨hy, hy', hx⟩ := generators_properties hdim he.symm
    exact ⟨y, x, z, hy, hy', hx, he.symm, hz.symm⟩

end Parameters

section Blowup

private theorem eval_map_eq_zero_of_relation {R B K F : Type u}
    [CommRing R] [CommRing B] [Field K] [Field F] [Algebra R B] [Algebra R K] [Algebra B F]
    (j : K →+* F) (hj : j.comp (algebraMap R K) = (algebraMap B F).comp (algebraMap R B))
    {x y : R} {t : K} {z : B} (hx : algebraMap R K x ≠ 0)
    (ht : algebraMap R K x * t = algebraMap R K y)
    (hz : algebraMap R B x * z = algebraMap R B y) {p : R[X]} (hp : aeval z p = 0) :
    (p.map (algebraMap R K)).eval t = 0 := by
  have he (r : R) : j (algebraMap R K r) = algebraMap B F (algebraMap R B r) :=
    DFunLike.congr_fun hj r
  have hjt : j t = algebraMap B F z := by
    have H := congrArg j ht
    rw [map_mul, he] at H
    apply mul_left_cancel₀ ((map_ne_zero_iff j j.injective).mpr hx)
    rw [he] at H ⊢
    rw [H, ← map_mul, hz]
  rw [eval_map]
  apply j.injective
  simp only [hom_eval₂, hj, hjt, map_zero]
  simpa only [aeval_def, hom_eval₂, map_zero] using congrArg (algebraMap B F) hp

private theorem linear_relation_dvd_of_isRoot {R K : Type u}
    [CommRing R] [IsDomain R] [IsGCDMonoid R] [Field K] [Algebra R K] [IsFractionRing R K]
    {x y : R} (hx : Prime x) (hy : ¬ x ∣ y) {t : K}
    (ht : algebraMap R K x * t = algebraMap R K y) {p : R[X]}
    (hp : IsRoot (p.map (algebraMap R K)) t) : C x * X - C y ∣ p := by
  let q : R[X] := C x * X - C y
  have hq : q.IsPrimitive := by
    rw [isPrimitive_iff_isUnit_of_C_dvd]
    intro r hr
    have hc := (C_dvd_iff_dvd_coeff r q).mp hr
    have hrx : r ∣ x := by simpa [q, coeff_sub, coeff_C_mul_X, coeff_C] using hc 1
    have hry : r ∣ y := by simpa [q, coeff_sub, coeff_C_mul_X, coeff_C] using hc 0
    exact (hx.irreducible.dvd_iff.mp hrx).resolve_right (fun h => hy (h.dvd.trans hry))
  have hqmap : q.map (algebraMap R K) = C (algebraMap R K x) * (X - C t) := by
    simp only [q, Polynomial.map_sub, Polynomial.map_mul, map_C, map_X]
    rw [mul_sub, ← map_mul, ht]
  have hxK : algebraMap R K x ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hx.ne_zero
  apply hq.dvd_of_fraction_map_dvd_fraction_map (K := K)
  rw [hqmap, (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hxK)).mul_left_dvd]
  exact dvd_iff_isRoot.mpr hp

private theorem linear_relation_dvd_of_aeval_eq_zero {R B K F : Type u}
    [CommRing R] [IsDomain R] [IsGCDMonoid R] [CommRing B] [Algebra R B]
    [Field K] [Field F] [Algebra R K] [Algebra B F]
    [IsFractionRing R K] [IsFractionRing B F]
    (hinj : Function.Injective (algebraMap R B)) {x y : R}
    (hx : Prime x) (hy : ¬ x ∣ y) {z : B}
    (hz : algebraMap R B x * z = algebraMap R B y) {p : R[X]} (hp : aeval z p = 0) :
    C x * X - C y ∣ p := by
  let g : R →+* F := (algebraMap B F).comp (algebraMap R B)
  have hg : Function.Injective g := (IsFractionRing.injective B F).comp hinj
  let j : K →+* F := IsFractionRing.lift hg
  have hj : j.comp (algebraMap R K) = g :=
    RingHom.ext (IsFractionRing.lift_algebraMap hg)
  let t : K := algebraMap R K y / algebraMap R K x
  have hxK : algebraMap R K x ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hx.ne_zero
  have hxt : algebraMap R K x * t = algebraMap R K y := by
    dsimp [t]
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ hxK]
  exact linear_relation_dvd_of_isRoot hx hy hxt (eval_map_eq_zero_of_relation j hj hxK hxt hz hp)

/-- The quotient of the parameter chart by its exceptional parameter is the
polynomial ring over the residue field, with the ratio of the two parameters as variable. -/
theorem exists_chart_quotient {R B : Type u} [CommRing R] [IsRegularLocalRing R]
    [CommRing B] [IsDomain B] [Algebra R B] (hinj : Function.Injective (algebraMap R B))
    (x y : R) (hx : x ∈ maximalIdeal R) (hx' : x ∉ (maximalIdeal R)^2)
    (hy : y ∉ Ideal.span {x}) (hm : maximalIdeal R = Ideal.span ({x, y} : Set R))
    (z : B) (hz : algebraMap R B x * z = algebraMap R B y)
    (hgen : Algebra.adjoin R ({z} : Set B) = ⊤) :
    ∃ f : B →+* (ResidueField R)[X], Function.Surjective f ∧
      RingHom.ker f = Ideal.span {algebraMap R B x} ∧ f z = X ∧
      ∀ r : R, f (algebraMap R B r) = C (residue R r) := by
  let e : R[X] →+* B := (aeval z).toRingHom
  let g : R[X] →+* (ResidueField R)[X] := mapRingHom (residue R)
  have he : Function.Surjective e := (AlgHom.range_eq_top _).mp
    ((Algebra.adjoin_singleton_eq_range_aeval R z).symm.trans hgen)
  have hg : Function.Surjective g := Polynomial.map_surjective _ residue_surjective
  have hyM : y ∈ maximalIdeal R := hm.symm ▸ Ideal.subset_span (by simp)
  have hle : RingHom.ker e ≤ RingHom.ker g := by
    intro p hp
    have hp' : aeval z p = 0 := RingHom.mem_ker.mp hp
    have : IsDomain R := IsRegularLocalRing.isDomain R
    have := IsRegularLocalRing.uniqueFactorizationMonoid R
    obtain ⟨r, hr⟩ := linear_relation_dvd_of_aeval_eq_zero
      (K := FractionRing R) (F := FractionRing B) hinj
      (IsRegularLocalRing.prime_of_parameter R x hx hx')
      (fun h => hy (Ideal.mem_span_singleton.mpr h)) hz hp'
    apply RingHom.mem_ker.mpr
    change p.map (residue R) = 0
    rw [hr]
    simp [(residue_eq_zero_iff x).mpr hx, (residue_eq_zero_iff y).mpr hyM]
  let f := e.liftOfSurjective he ⟨g, hle⟩
  have hfe : f.comp e = g := RingHom.liftOfSurjective_comp e he ⟨g, hle⟩
  have hfa (p : R[X]) : f (e p) = g p := DFunLike.congr_fun hfe p
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro p
    obtain ⟨q, rfl⟩ := hg p
    exact ⟨e q, hfa q⟩
  · have hmap : (RingHom.ker g).map e = RingHom.ker f := by
      rw [← hfe, ← RingHom.comap_ker, Ideal.map_comap_of_surjective e he]
    have heC : e.comp C = algebraMap R B := RingHom.ext fun r => aeval_C z r
    rw [← hmap, Polynomial.ker_mapRingHom, ker_residue, Ideal.map_map, heC, hm,
      Ideal.map_span, Set.image_insert_eq, Set.image_singleton]
    exact Ideal.span_pair_eq_span_left_iff_dvd.mpr ⟨z, hz.symm⟩
  · simpa [e, g] using hfa (X : R[X])
  · intro r
    simpa [e, g] using hfa (C r)

/-- A localization of a chart at a prime strictly above the exceptional ideal is a
two-dimensional regular local ring. -/
theorem regular_chart_localization {R B : Type u} [CommRing R] [IsRegularLocalRing R]
    [CommRing B] [IsDomain B] [IsNoetherianRing B] (a : B) (ha : a ≠ 0)
    (f : B →+* (ResidueField R)[X]) (hf : Function.Surjective f)
    (hker : RingHom.ker f = Ideal.span {a}) (P : Ideal B) [P.IsPrime]
    (hp : a ∈ P) (hneq : P ≠ RingHom.ker f) :
    IsRegularLocalRing (Localization.AtPrime P) ∧ ringKrullDim (Localization.AtPrime P) = 2 := by
  let S := Localization.AtPrime P
  have : IsNoetherianRing S := IsLocalization.isNoetherianRing P.primeCompl S inferInstance
  have hK : (RingHom.ker f).IsPrime := RingHom.ker_isPrime f
  have hKP : RingHom.ker f ≤ P := by
    rw [hker, Ideal.span_le, Set.singleton_subset_iff]
    exact hp
  have hbot : (⊥ : Ideal B) < RingHom.ker f := by
    rw [bot_lt_iff_ne_bot, hker]
    exact Ideal.span_singleton_eq_bot.not.mpr ha
  have hheight : (2 : ℕ∞) ≤ P.height := by
    have hh1 : (1 : ℕ∞) ≤ (RingHom.ker f).height := by
      simpa using Ideal.height_add_one_le_of_lt_of_isPrime hbot
    have hh2 := Ideal.height_add_one_le_of_lt_of_isPrime (lt_of_le_of_ne hKP hneq.symm)
    change (1 : ℕ∞) + 1 ≤ P.height
    exact (add_le_add hh1 le_rfl).trans hh2
  have hlo : (2 : WithBot ℕ∞) ≤ ringKrullDim S := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height P S]
    exact WithBot.coe_le_coe.mpr hheight
  obtain ⟨c, hc⟩ := IsPrincipalIdealRing.principal (P.map f)
  obtain ⟨b, _, hfb⟩ := Ideal.mem_image_of_mem_map_of_surjective f hf
    (show c ∈ P.map f by rw [hc]; exact Ideal.mem_span_singleton_self c)
  let J := Ideal.span ({a, b} : Set B)
  have hJK : RingHom.ker f ≤ J := by
    rw [hker, Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.subset_span (by simp)
  have hfa : f a = 0 := RingHom.mem_ker.mp (hker.symm ▸ Ideal.mem_span_singleton_self a)
  have hmap : J.map f = P.map f := by
    rw [hc]
    simp only [J, Ideal.map_span, Set.image_insert_eq, Set.image_singleton, hfa, hfb,
      Ideal.span_insert_zero]
  have hJP : J = P := by
    have h := congrArg (Ideal.comap f) hmap
    rw [Ideal.comap_map_of_surjective f hf, Ideal.comap_map_of_surjective f hf,
      ← RingHom.ker_eq_comap_bot, sup_eq_left.mpr hJK, sup_eq_left.mpr hKP] at h
    exact h
  have hmax : maximalIdeal S = Ideal.span
      ({algebraMap B S a, algebraMap B S b} : Set S) := by
    refine (Localization.AtPrime.map_eq_maximalIdeal (I := P)).symm.trans ?_
    change P.map (algebraMap B S) = _
    calc
      P.map (algebraMap B S) = J.map (algebraMap B S) :=
        congrArg (Ideal.map (algebraMap B S)) hJP.symm
      _ = _ := by simp only [J, Ideal.map_span, Set.image_pair]
  have hspan : (maximalIdeal S).spanFinrank ≤ 2 := by
    rw [hmax]
    exact (Submodule.spanFinrank_span_le_ncard_of_finite
      ((Set.finite_singleton (algebraMap B S b)).insert (algebraMap B S a))).trans
      (by simpa using Set.ncard_insert_le (algebraMap B S a) ({algebraMap B S b} : Set S))
  have hspan' : ((maximalIdeal S).spanFinrank : WithBot ℕ∞) ≤ 2 := by
    exact_mod_cast hspan
  have hhi := (ringKrullDim_le_spanFinrank_maximalIdeal S).trans hspan'
  exact ⟨IsRegularLocalRing.of_spanFinrank_maximalIdeal_le S (hspan'.trans hlo),
    le_antisymm hhi hlo⟩

end Blowup

section LocalizationAtCenter

/-- Localization at the center of the valuation embeds locally in the valuation ring and
has the same fraction field as the base ring. -/
theorem exists_center {R B F : Type u} [CommRing R] [CommRing B] [IsDomain B] [Field F]
    [Algebra R F] [IsFractionRing R F] [Algebra R B]
    (V : ValuationSubring F) (g : B →+* V) (hg : Function.Injective g)
    (ht : (V.subtype.comp g).comp (algebraMap R B) = algebraMap R F)
    (P : Ideal B) [P.IsPrime] (hp : P = RingHom.ker ((residue V).comp g)) :
    ∃ j : Localization.AtPrime P →+* V, IsLocalHom j ∧ Function.Injective j ∧
      j.comp (algebraMap B (Localization.AtPrime P)) = g ∧
      letI := (V.subtype.comp j).toAlgebra
      IsFractionRing (Localization.AtPrime P) F := by
  let S := Localization.AtPrime P
  let i := algebraMap B S
  have hP : (maximalIdeal V).comap g = P := by
    rw [← ker_residue, RingHom.comap_ker, ← hp]
  have hunit (s : P.primeCompl) : IsUnit (g s) := by
    apply (residue_ne_zero_iff_isUnit (g s)).mp
    intro h
    apply s.property
    exact (congrArg (fun I : Ideal B => (s : B) ∈ I) hp).mpr (RingHom.mem_ker.mpr h)
  let j : S →+* V := IsLocalization.lift hunit
  have hj : j.comp i = g := RingHom.ext (IsLocalization.lift_eq hunit)
  have hji : Function.Injective j := by
    apply (IsLocalization.lift_injective_iff (S := S) hunit).mpr
    intro x y
    exact (IsLocalization.injective S P.primeCompl_le_nonZeroDivisors).eq_iff.trans
      hg.eq_iff.symm
  refine ⟨j, ?_, hji, hj, ?_⟩
  · apply ((IsLocalRing.local_hom_TFAE j).out 1 4).mpr
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_le_iff_le_comap,
      Ideal.comap_comap, hj, hP]
  · let : Algebra S F := (V.subtype.comp j).toAlgebra
    have : FaithfulSMul S F :=
      (faithfulSMul_iff_algebraMap_injective S F).mpr (V.subtype_injective.comp hji)
    have hcomp (r : R) : algebraMap S F (i (algebraMap R B r)) = algebraMap R F r := by
      change V.subtype ((j.comp i) (algebraMap R B r)) = algebraMap R F r
      rw [hj]
      exact DFunLike.congr_fun ht r
    refine IsFractionRing.of_field S F ?_
    intro z
    obtain ⟨x, y, -, hz⟩ := IsFractionRing.div_surjective R z
    exact ⟨i (algebraMap R B x), i (algebraMap R B y), by rw [hcomp, hcomp, hz]⟩

end LocalizationAtCenter

end SectionConjecture.SectionExtension
