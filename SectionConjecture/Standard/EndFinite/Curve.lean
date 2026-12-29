import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.CurveGeometry
import OAI.AlgebraicGeometry.IntersectionTheory.ProjectionFormula.HeightOneEscape
import OAI.AlgebraicGeometry.NumericalDimension.PrimeSpecialization
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
import TauCeti.RingTheory.KrullDimension.FiniteType

/-!
# Curves through a point

* `exists_curve`: let `X` be an integral scheme locally of finite type over a field, `x` a closed
  point and `Z ≠ X` a closed subset that contains `x`. There is an integral closed curve in `X`
  that passes through `x` and is not contained in `Z`.
* `isFinite_of_curve`: a proper morphism from an integral curve that takes two different values
  is finite.
-/

open AlgebraicGeometry CategoryTheory TopologicalSpace
open OAI.AlgebraicGeometry.FunctionFieldBSD.Mu OAI.NumberTheory.Transcendence

namespace SectionConjecture.Standard.EndFinite

/-- In a finitely generated domain over a field, a maximal ideal `m` and a nonzero `h ∈ m` admit
a prime `P ≤ m` with `h ∉ P` and `dim A / P = 1`. -/
theorem exists_prime_dim_one (k : Type*) {A : Type*} [Field k] [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A] (m : Ideal A) [m.IsMaximal] {h : A} (hm : h ∈ m)
    (h0 : h ≠ 0) :
    ∃ P : Ideal A, P.IsPrime ∧ P ≤ m ∧ h ∉ P ∧ ringKrullDim (A ⧸ P) = 1 := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  obtain ⟨P, ⟨hP, hPm, hhP⟩, hmax⟩ := exists_maximal_of_wellFoundedGT
    (fun P : Ideal A => P.IsPrime ∧ P ≤ m ∧ h ∉ P) ⟨⊥, Ideal.isPrime_bot, bot_le, by simpa⟩
  refine ⟨P, hP, hPm, hhP, ?_⟩
  let q := Ideal.Quotient.mk P
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  have hker : RingHom.ker q ≤ m := by rwa [Ideal.mk_ker]
  let n : Ideal (A ⧸ P) := m.map q
  have hcomap : n.comap q = m := by
    rw [Ideal.comap_map_of_surjective' q hq, sup_eq_left.mpr hker]
  have : n.IsMaximal := (Ideal.map_eq_top_or_isMaximal_of_surjective q hq ‹_›).resolve_left
    fun e => ‹m.IsMaximal›.ne_top (by rw [← hcomap, show n = ⊤ from e, Ideal.comap_top])
  have hhq : q h ≠ 0 := by rwa [ne_eq, Ideal.Quotient.eq_zero_iff_mem]
  have hhn : q h ∈ n := Ideal.mem_map_of_mem q hm
  rw [← TauCeti.height_eq_ringKrullDim_of_isMaximal k n]
  refine WithBot.coe_injective.eq_iff.mpr (le_antisymm ?_ ?_)
  · by_contra hlt
    let L := Localization.AtPrime n
    have hinj : Function.Injective (algebraMap (A ⧸ P) L) :=
      IsLocalization.injective L n.primeCompl_le_nonZeroDivisors
    obtain ⟨p, hp, hhp⟩ :=
      OAI.AlgebraicGeometry.IntersectionTheory.ProjectionFormula.HeightOneEscape.exists_prime L
        (by
          rw [← WithBot.coe_lt_coe, IsLocalRing.maximalIdeal_height_eq_ringKrullDim,
            IsLocalization.AtPrime.ringKrullDim_eq_height n L]
          exact WithBot.coe_lt_coe.mpr (lt_of_not_ge hlt))
        (algebraMap _ L (q h)) ((map_ne_zero_iff _ hinj).mpr hhq)
    let Q := (p.asIdeal.comap (algebraMap (A ⧸ P) L)).comap q
    have hPQ : P ≤ Q := fun a ha => by
      change algebraMap _ L (q a) ∈ p.asIdeal
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
      exact zero_mem _
    have hQm : Q ≤ m := by
      rw [← hcomap]
      refine Ideal.comap_mono ?_
      exact (Ideal.comap_mono (IsLocalRing.le_maximalIdeal p.isPrime.ne_top)).trans
        (IsLocalization.AtPrime.under_maximalIdeal L n).le
    have hQP : Q ≤ P := hmax ⟨inferInstance, hQm, hhp⟩ hPQ
    have hbot : p.asIdeal.comap (algebraMap (A ⧸ P) L) = ⊥ := by
      rw [eq_bot_iff]
      intro b hb
      obtain ⟨a, rfl⟩ := hq b
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (hQP hb)
    have hp0 : p.asIdeal = ⊥ := by
      rw [← IsLocalization.map_under n.primeCompl L p.asIdeal]
      change Ideal.map _ (p.asIdeal.comap (algebraMap (A ⧸ P) L)) = ⊥
      rw [hbot, Ideal.map_bot]
    rw [hp0] at hp
    simp at hp
  · rw [Order.one_le_iff_ne_zero]
    refine Ideal.height_eq_zero_iff_eq_bot.not.mpr fun e => hhq ?_
    rwa [e, Ideal.mem_bot] at hhn

/-- Let `X` be an integral scheme locally of finite type over a field, `x` a closed point of `X`
and `Z ≠ X` a closed subset with `x ∈ Z`. Then there is an integral closed subscheme `C` of
dimension one that contains `x` and is not contained in `Z`. -/
theorem exists_curve {k : Type} [Field k] {X : Scheme.{0}} [IsIntegral X]
    (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] {x : X} (hx : IsClosed {x}) {Z : Set X}
    (hZ : IsClosed Z) (hne : Z ≠ Set.univ) (hxZ : x ∈ Z) :
    ∃ (C : Scheme.{0}) (i : C ⟶ X), IsClosedImmersion i ∧ IsIntegral C ∧
      topologicalKrullDim C = 1 ∧ x ∈ Set.range i ∧ ¬ Set.range i ⊆ Z := by
  obtain ⟨R, g, _, ⟨y, rfl⟩, -⟩ :=
    X.exists_affine_mem_range_and_range_subset (x := x) (U := ⊤) (by simp)
  obtain ⟨φ, hφ⟩ : ∃ φ, Spec.map φ = g ≫ s := ⟨_, Spec.map_preimage _⟩
  let := φ.hom.toAlgebra
  have : Algebra.FiniteType k R :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType) (φ := φ)).mp (hφ ▸ inferInstance)
  have : Nonempty (Spec R) := ⟨y⟩
  have : IsIntegral (Spec R) := isIntegral_of_isOpenImmersion g
  have : IsDomain R := (affine_isIntegral_iff R).mp this
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
  have hy : IsClosed ({y} : Set (Spec R)) := by
    have := hx.preimage g.continuous
    rwa [← Set.image_singleton, g.isOpenEmbedding.injective.preimage_image] at this
  have : y.asIdeal.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal y).mp hy
  obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal (g ⁻¹' Z)).mp
    (hZ.preimage g.continuous)
  have hI0 : I ≠ ⊥ := by
    rintro rfl
    rw [Submodule.bot_coe, PrimeSpectrum.zeroLocus_singleton_zero] at hI
    refine hne (Set.eq_univ_of_univ_subset ?_)
    rw [← (g.isOpenEmbedding.isOpen_range.dense ⟨_, y, rfl⟩).closure_eq]
    refine closure_minimal ?_ hZ
    rintro _ ⟨z, rfl⟩
    exact (Set.eq_univ_iff_forall.mp hI) z
  obtain ⟨h, hhI, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI0
  have hyI : y ∈ PrimeSpectrum.zeroLocus (I : Set R) := hI ▸ hxZ
  obtain ⟨P, hP, hPm, hhP, hdim⟩ := exists_prime_dim_one k y.asIdeal (hyI hhI) h0
  let q : Spec (.of (R ⧸ P)) ⟶ Spec R := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk P))
  have : IsClosedImmersion q :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have hrange : Set.range q = PrimeSpectrum.zeroLocus (P : Set R) := by
    have := range_comap_of_surjective _ (Ideal.Quotient.mk P)
      Ideal.Quotient.mk_surjective
    rw [Ideal.mk_ker] at this
    exact this
  let f := q ≫ g
  have : IsNoetherianRing (CommRingCat.of (R ⧸ P)) :=
    inferInstanceAs (IsNoetherianRing (R ⧸ P))
  have : IsDomain (CommRingCat.of (R ⧸ P)) := inferInstanceAs (IsDomain (R ⧸ P))
  have : QuasiCompact f := quasiCompact_of_noetherianSpace_source f
  have hint : IsIntegral f.image := OAI.NumericalDimensionOne.integral_image f
  have hsub (z) (hz : z ∈ PrimeSpectrum.zeroLocus (P : Set R)) : g z ∈ Set.range f.imageι := by
    rw [← hrange] at hz
    obtain ⟨w, rfl⟩ := hz
    refine ⟨f.toImage w, ?_⟩
    rw [← Scheme.Hom.comp_apply, f.toImage_imageι]
    rfl
  refine ⟨f.image, f.imageι, inferInstance, hint, ?_, hsub y hPm, fun hle => ?_⟩
  · rw [← TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_isOpenEmbedding_of_locallyOfFiniteType
      (f.imageι ≫ s) f.toImage.isOpenEmbedding]
    exact (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _).trans hdim
  · exact hhP ((Set.ext_iff.mp hI ⟨P, hP⟩).mp (hle (hsub ⟨P, hP⟩ fun _ ha => ha)) hhI)

/-- A proper morphism from an integral noetherian scheme of dimension one that takes two
different values is finite. -/
theorem isFinite_of_curve {C Y : Scheme.{0}} [IsIntegral C] [AlgebraicGeometry.IsNoetherian C]
    (f : C ⟶ Y) [IsProper f] (hd : topologicalKrullDim C ≤ 1) {a b : C} (hab : f a ≠ f b) :
    IsFinite f := by
  rw [Scheme.topologicalKrullDim_eq] at hd
  have : LocallyQuasiFinite f := by
    refine .of_finite_preimage_singleton f fun y => ?_
    by_cases hy : ∃ c, c ≠ genericPoint C ∧ f c = y
    · obtain ⟨c, hc, rfl⟩ := hy
      have hc' : IsClosed {f c} := by
        rw [← Set.image_singleton]
        exact f.isClosedMap _ (CurveGeom.closed hd c hc)
      refine CurveGeom.finite hd (hc'.preimage f.continuous) fun h => hab ?_
      have h (z) : f z = f c := Set.eq_univ_iff_forall.mp h z
      rw [h a, h b]
    · push Not at hy
      refine (Set.finite_singleton (genericPoint C)).subset fun c hc => ?_
      by_contra hne
      exact hy c hne hc
  exact .of_isProper_of_locallyQuasiFinite f

end SectionConjecture.Standard.EndFinite
