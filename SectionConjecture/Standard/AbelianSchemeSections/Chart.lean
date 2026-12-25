import Mathlib.RingTheory.Ideal.UFD
import Mathlib.RingTheory.KrullDimension.Field
import OAI.NumberTheory.Transcendence.Geo.Smooth.PD
import SectionConjecture.Standard.WeilExtension.Hartogs

/-!
# Regular parameters and extension into a fixed affine chart
-/

open AlgebraicGeometry CategoryTheory

namespace SectionConjecture.SectionExtension

universe u

/-- A parameter defines a regular prime quotient of smaller dimension. Every prime of
height at most one lies with it in a prime of height at most two. -/
theorem exists_parameter (R : Type u) [CommRing R] [IsRegularLocalRing R]
    (hd : 2 < ringKrullDim R) :
    ∃ I : Ideal R, I.IsPrime ∧ I.height ≤ 1 ∧ IsRegularLocalRing (R ⧸ I) ∧
      ringKrullDim (R ⧸ I) < ringKrullDim R ∧
      ∀ P : Ideal R, P.IsPrime → P.height ≤ 1 →
        ∃ Q : Ideal R, Q.IsPrime ∧ Q.height ≤ 2 ∧ I ≤ Q ∧ P ≤ Q := by
  classical
  have : IsDomain R := IsRegularLocalRing.isDomain _
  have hR : ¬ IsField R := by
    intro h
    rw [ringKrullDim_eq_zero_of_isField h] at hd
    norm_num at hd
  obtain ⟨x, hx, hx', -⟩ := IsRegularLocalRing.exists_parameter R hR
  let I := Ideal.span ({x} : Set R)
  have hreg : IsRegularLocalRing (R ⧸ I) := IsRegularLocalRing.quotient_singleton hx hx'
  have hI : I.IsPrime :=
    (Ideal.Quotient.isDomain_iff_prime I).mp (IsRegularLocalRing.isDomain (R ⧸ I))
  refine ⟨I, hI, ?_, hreg, ?_, ?_⟩
  · have hh := Ideal.height_span_le_ncard_of_span_ne_top (Set.finite_singleton x) hI.ne_top
    simpa using hh
  · have he := IsLocalRing.embeddingDim_quotient_singleton x hx hx'
    have hlt : IsLocalRing.embeddingDim (R ⧸ I) < IsLocalRing.embeddingDim R :=
      he.symm ▸ Nat.lt_add_of_pos_left Nat.one_pos
    rw [IsRegularLocalRing.dim_eq (R ⧸ I), IsRegularLocalRing.dim_eq R]
    exact_mod_cast hlt
  · intro P hP hPh
    have := IsRegularLocalRing.uniqueFactorizationMonoid R
    have hprincipal : P.IsPrincipal := by
      by_cases h0 : P.height = 0
      · rw [Ideal.height_eq_zero_iff_eq_bot.mp h0]
        exact bot_isPrincipal
      · exact UniqueFactorizationMonoid.isPrincipal_of_height_eq_one
          (le_antisymm hPh (Order.one_le_iff_ne_zero.mpr h0))
    obtain ⟨y, hy⟩ := hprincipal
    have hy' : y ∈ IsLocalRing.maximalIdeal R :=
      IsLocalRing.le_maximalIdeal hP.ne_top (hy ▸ Ideal.subset_span (by simp))
    let s : Finset R := {x, y}
    have hs : Ideal.span (s : Set R) ≤ IsLocalRing.maximalIdeal R := by
      apply Ideal.span_le.mpr
      simpa [s] using Set.pair_subset hx hy'
    obtain ⟨Q, hQ, -⟩ := Ideal.exists_minimalPrimes_le hs
    have hcard : s.card ≤ 2 := Finset.card_le_two
    refine ⟨Q, hQ.isPrime, (Ideal.height_le_card_of_mem_minimalPrimes_span_finset hQ).trans ?_,
      ?_, ?_⟩
    · exact_mod_cast hcard
    · apply Ideal.span_le.mpr
      exact Set.singleton_subset_iff.mpr (hQ.le (Ideal.subset_span (by simp [s])))
    · rw [hy]
      apply Ideal.span_le.mpr
      exact Set.singleton_subset_iff.mpr (hQ.le (Ideal.subset_span (by simp [s])))

/-- Localization at a prime of height at most two is regular local of dimension at most two. -/
theorem localization_regular_dim {R : Type u} [CommRing R] [IsRegularLocalRing R]
    (Q : Ideal R) [Q.IsPrime] (hq : Q.height ≤ 2) :
    IsRegularLocalRing (Localization.AtPrime Q) ∧
      ringKrullDim (Localization.AtPrime Q) ≤ 2 := by
  have : IsDomain R := IsRegularLocalRing.isDomain _
  refine ⟨IsRegularLocalRing.localization R (Localization.AtPrime Q) Q.primeCompl, ?_⟩
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height Q (Localization.AtPrime Q)]
  exact WithBot.coe_le_coe.mpr hq

/-- A rational map into a fixed affine chart extends over a regular local ring when
it extends into the chart at all primes of height at most one. -/
theorem exists_extension_in_affine {R F : Type u} [CommRing R] [IsRegularLocalRing R]
    [Field F] [Algebra R F] [IsFractionRing R F] {X : Scheme.{u}}
    (x : Spec (.of F) ⟶ X) (H : X.Opens) (hH : IsAffineOpen H)
    (h : ∀ (P : Ideal R) [P.IsPrime], P.height ≤ 1 →
      ∃ (j : Localization.AtPrime P →+* F) (z : Spec (.of (Localization.AtPrime P)) ⟶ X),
        j.comp (algebraMap R (Localization.AtPrime P)) = algebraMap R F ∧
        Spec.map (CommRingCat.ofHom j) ≫ z = x ∧ Set.range z.base ⊆ H) :
    ∃ z : Spec (.of R) ⟶ X, Spec.map (CommRingCat.ofHom (algebraMap R F)) ≫ z = x := by
  have : IsDomain R := IsRegularLocalRing.isDomain R
  have : UniqueFactorizationMonoid R := IsRegularLocalRing.uniqueFactorizationMonoid R
  let ι := hH.fromSpec
  have hι : Set.range ι = H := hH.range_fromSpec
  have hx : Set.range x ⊆ Set.range ι := by
    obtain ⟨j, z, _, hz, hzH⟩ := h (⊥ : Ideal R) (by simp [Ideal.height_bot])
    rw [hι, ← hz]
    rintro _ ⟨t, rfl⟩
    exact hzH ⟨Spec.map (CommRingCat.ofHom j) t, rfl⟩
  let xH := IsOpenImmersion.lift ι x hx
  let f := (Spec.preimage xH).hom
  let i := algebraMap R F
  have hi : Function.Injective i := IsFractionRing.injective R F
  have hmem (s : Γ(X, H)) : f s ∈ i.range := by
    apply WeilExtension.mem_range_of_regular_in_codimension_one i hi
    intro P hP hheight
    let : P.IsPrime := hP
    obtain ⟨j, z, hj, hz, hzH⟩ := h P hheight
    have hz' : Set.range z ⊆ Set.range ι := by
      rw [hι]
      exact hzH
    let zH := IsOpenImmersion.lift ι z hz'
    have hcomp : Spec.map (CommRingCat.ofHom j) ≫ zH = xH := by
      rw [← cancel_mono ι, Category.assoc]
      rw [show zH ≫ ι = z from IsOpenImmersion.lift_fac _ _ _,
        show xH ≫ ι = x from IsOpenImmersion.lift_fac _ _ _, hz]
    have hmaps := congrArg Spec.preimage hcomp
    rw [Spec.preimage_comp, Spec.preimage_map] at hmaps
    have hs : j ((Spec.preimage zH).hom s) = f s :=
      congrArg (fun φ : Γ(X, H) ⟶ CommRingCat.of F ↦ φ.hom s) hmaps
    obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj P.primeCompl ((Spec.preimage zH).hom s)
    have hj' (r : R) : j (algebraMap R (Localization.AtPrime P) r) = i r :=
      RingHom.congr_fun hj r
    have he := congrArg j hab
    rw [map_mul, hj', hj', hs, mul_comm] at he
    exact ⟨a, b, b.2, he⟩
  let e : R ≃+* i.range :=
    RingEquiv.ofBijective i.rangeRestrict
      ⟨fun a b hab ↦ hi (congrArg Subtype.val hab), i.rangeRestrict_surjective⟩
  let g := e.symm.toRingHom.comp (f.codRestrict i.range hmem)
  have hg : CommRingCat.ofHom g ≫ CommRingCat.ofHom i = Spec.preimage xH := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro s
    exact congrArg Subtype.val (e.apply_symm_apply (f.codRestrict i.range hmem s))
  refine ⟨Spec.map (CommRingCat.ofHom g) ≫ ι, ?_⟩
  rw [← Spec.map_comp_assoc, hg, Spec.map_preimage]
  exact IsOpenImmersion.lift_fac _ _ _

end SectionConjecture.SectionExtension
