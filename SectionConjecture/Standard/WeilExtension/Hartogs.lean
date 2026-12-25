import Mathlib.AlgebraicGeometry.Properties
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Defs
import Mathlib.Tactic.LinearCombination

/-!
# Hartogs extension into an affine scheme over a factorial local ring
-/

noncomputable section

namespace SectionConjecture.WeilExtension

universe u

/-- **Algebraic Hartogs step over a Noetherian UFD.** Let `f : R →+* B` be an injective ring
homomorphism from a Noetherian unique factorization domain to a domain. If `s : B` can be written
as a fraction with denominator outside `p` for every prime `p` of `R` of height at most one, then
`s` lies in the range of `f`.

The prime `⊥` provides a nonzero denominator, and the primes `(p)` with `p` a prime element allow
its prime factors to be cancelled one at a time. -/
theorem mem_range_of_regular_in_codimension_one {R B : Type*} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [UniqueFactorizationMonoid R] [CommRing B] [IsDomain B]
    (f : R →+* B) (hf : Function.Injective f) (s : B)
    (h : ∀ p : Ideal R, p.IsPrime → p.height ≤ 1 → ∃ a b : R, b ∉ p ∧ f b * s = f a) :
    ∃ a : R, f a = s := by
  have key : ∀ b : R, b ≠ 0 → ∀ a : R, f b * s = f a → ∃ c : R, f c = s := by
    intro b
    induction b using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ =>
      intro hb
      exact (hb rfl).elim
    | h₂ x hx =>
      intro _ a hxa
      obtain ⟨v, hv⟩ := hx.exists_left_inv
      refine ⟨v * a, ?_⟩
      rw [map_mul, ← hxa, ← mul_assoc, ← map_mul, hv, map_one, one_mul]
    | h₃ b p hb hp ih =>
      intro _ a hpa
      rw [map_mul] at hpa
      obtain ⟨c, d, hd, hds⟩ := h (Ideal.span {p})
        ((Ideal.span_singleton_prime hp.ne_zero).mpr hp)
        (Ideal.height_span_singleton_le_one hp.not_isUnit)
      rw [Ideal.mem_span_singleton] at hd
      have e : d * a = p * (b * c) := by
        apply hf
        simp only [map_mul]
        linear_combination (f p * f b) * hds - f d * hpa
      have hdvd : p ∣ d * a := ⟨b * c, e⟩
      obtain ⟨a', rfl⟩ := (hp.dvd_or_dvd hdvd).resolve_left hd
      have hfp : f p ≠ 0 := fun h0 => hp.ne_zero (hf (h0.trans (map_zero f).symm))
      refine ih hb a' (mul_left_cancel₀ hfp ?_)
      rw [← mul_assoc, hpa, map_mul]
  have hbot : (⊥ : Ideal R).IsPrime :=
    Ideal.isPrime_iff.mpr
      ⟨bot_ne_top, fun {x y} hxy => by simpa [Ideal.mem_bot, mul_eq_zero] using hxy⟩
  have hheight : (⊥ : Ideal R).height ≤ 1 := by
    rw [Ideal.height_bot]
    exact zero_le_one
  obtain ⟨a, b, hb, hab⟩ := h ⊥ hbot hheight
  exact key b (fun h0 => hb (Ideal.mem_bot.mpr h0)) a hab

open AlgebraicGeometry CategoryTheory

/-- The restriction of functions on an affine scheme to an open. -/
noncomputable abbrev restriction (R : CommRingCat.{u}) (U : (Spec R).Opens) :
    R ⟶ Γ(Spec R, U) :=
  (Scheme.ΓSpecIso R).inv ≫ (Spec R).presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op

/-- Restriction to a nonempty open of the spectrum of a domain is injective. -/
theorem restriction_injective (R : CommRingCat.{u}) [IsDomain R]
    (U : (Spec R).Opens) (h : Nonempty U) : Function.Injective (restriction R U).hom := by
  let : Nonempty U := h
  exact (map_injective_of_isIntegral (Spec R) (homOfLE (show U ≤ ⊤ from le_top))).comp
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso R).inv).injective

/-- A section on an open of an integral affine scheme has a denominator outside any prime
of that open. The relation obtained on a principal neighbourhood holds on the original open
by injectivity of restriction. -/
theorem sections_basic_fraction (R : CommRingCat.{u}) [IsDomain R]
    (U : (Spec R).Opens) (p : Spec R) (hp : p ∈ U) (s : Γ(Spec R, U)) :
    ∃ a b : R, b ∉ p.asIdeal ∧ (restriction R U).hom b * s = (restriction R U).hom a := by
  obtain ⟨_, ⟨_, ⟨f, rfl⟩, rfl⟩, hpf, hfU⟩ :=
    (PrimeSpectrum.isBasis_basic_opens (R := R)).exists_subset_of_mem_open hp U.isOpen
  let D : (Spec R).Opens := PrimeSpectrum.basicOpen f
  have hDU : D ≤ U := hfU
  let : Nonempty D := ⟨⟨p, hpf⟩⟩
  let r : Γ(Spec R, U) ⟶ Γ(Spec R, D) := (Spec R).presheaf.map (homOfLE hDU).op
  let : IsLocalization.Away f Γ(Spec R, D) := StructureSheaf.IsLocalization.to_basicOpen R f
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj f (r.hom s)
  have : p.asIdeal.IsPrime := (show PrimeSpectrum R from p).isPrime
  have hf : f ∈ p.asIdeal.primeCompl := (PrimeSpectrum.mem_basicOpen f p).mp hpf
  refine ⟨a, f ^ n, p.asIdeal.primeCompl.pow_mem hf n, ?_⟩
  have hcomp (x : R) : r.hom ((restriction R U).hom x) = algebraMap R Γ(Spec R, D) x := by
    change (restriction R U ≫ r).hom x = _
    rw [IsAffineOpen.algebraMap_Spec_obj]
    simp only [restriction, r, Category.assoc, ← Functor.map_comp, ← op_comp, homOfLE_comp]
  apply map_injective_of_isIntegral (Spec R) (homOfLE hDU)
  change r.hom ((restriction R U).hom (f ^ n) * s) = r.hom ((restriction R U).hom a)
  rw [map_mul, hcomp, hcomp, map_pow]
  simpa only [mul_comm] using ha

/-- If `R ⟶ Γ(Spec R, U)` is bijective, then every morphism from the open subscheme `U` to an
affine scheme `Y` extends to `Spec R`. Indeed `U.ι` is then an isomorphism on global sections,
and morphisms into `Y` are determined by their effect on global sections. -/
theorem affine_extension_of_bijective (R : CommRingCat.{u}) (U : (Spec R).Opens)
    (h : Function.Bijective (restriction R U).hom)
    {Y : Scheme.{u}} [IsAffine Y] (f : U.toScheme ⟶ Y) :
    ∃ g : Spec R ⟶ Y, U.ι ≫ g = f := by
  have h0 : IsIso ((Scheme.ΓSpecIso R).inv ≫
      (Spec R).presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op) :=
    (ConcreteCategory.isIso_iff_bijective (restriction R U)).mpr h
  have h1 : IsIso ((Spec R).presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op) :=
    IsIso.of_isIso_comp_left (Scheme.ΓSpecIso R).inv _
  -- Transport along the equality `U.ι ''ᵁ ⊤ = U`.
  have h2 : ∀ V : (Spec R).Opens, V = U →
      IsIso ((Spec R).presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op) := by
    rintro V rfl
    exact h1
  have h3 : IsIso U.ι.appTop := by
    rw [Scheme.Opens.ι_appTop]
    exact h2 (U.ι ''ᵁ ⊤) (by simp)
  have h4 : (f.appTop ≫ inv U.ι.appTop) ≫ U.ι.appTop = f.appTop := by
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  refine ⟨(Spec R).toSpecΓ ≫ Spec.map (f.appTop ≫ inv U.ι.appTop) ≫ Y.isoSpec.inv, ?_⟩
  rw [Scheme.toSpecΓ_naturality_assoc, ← Spec.map_comp_assoc, h4,
    ← Scheme.toSpecΓ_naturality_assoc, Scheme.toSpecΓ_isoSpec_inv, Category.comp_id]

end SectionConjecture.WeilExtension
