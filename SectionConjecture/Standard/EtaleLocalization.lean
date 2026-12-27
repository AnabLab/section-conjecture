import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.RingTheory.Valuation.ValuationRing
import OAI.NumberTheory.Transcendence.Shared.SmoothNormal
import SectionConjecture.Foundations.EtaleValueGroup
import SectionConjecture.Foundations.FundamentalInequality

/-!
# Localizations of étale algebras over a valuation ring

Let `A` be a valuation ring, `B` an étale `A`-algebra, `q` a prime of `B` over the maximal ideal
of `A`, and `R = B_q`. We prove that every nonzero element of `R` is a unit of `R` times the image
of an element of `A` (`exists_eq_unit_mul_of_etale`). So `R` is a valuation ring with the value
group of `A` (`valuationRing_of_forall_exists_eq_unit_mul`): this is Stacks, Tag 0ASJ, stated in
`Standard/EtaleValuationRing.lean`. The ring `A` is not assumed to be Noetherian.

**Proof.** Let `K` and `L` be the fields of fractions of `A` and `R`.

* `R` is an integrally closed domain, since `A` is one and `B` is smooth over `A`
  (`normal_stalk_of_smooth` of openai/math), and `A → R` is injective, since `R` is flat over `A`
  (`algebraMap_injective`).
* `L / K` is finite and separable (`finite_isSeparable`). By the local structure of étale
  algebras, `L = K(θ)` for a root `θ ∈ R` of a monic `f ∈ A[X]` such that `f'(θ)` is a unit
  of `R` (`exists_generator`).
* Embed `L` in a separable closure `N` of `K`, and let `V` be a valuation subring of `N` that
  dominates `R`, with valuation `v`. Then `V ∩ K = A`, because `A` is a valuation ring. By
  `EtaleValueGroup.exists_valuation_algebraMap_eq`, for every nonzero `y ∈ R` there is an `a ∈ A`
  with `v(a) = v(y)`.
* Every `x ∈ L` with `v(x) = 1` is a unit of `R` (`exists_unit_algebraMap_eq`). Indeed `x = b / s`
  with `b` and `s` integral over `A` and `v(s) = 1` (`FundamentalInequality.exists_mul_eq`). Since
  `R` is integrally closed, `b` and `s` lie in `R`; since `V` dominates `R`, they are units of `R`.
* For `x = y / a` this gives the claim (`exists_eq_unit_mul_algebraMap`).
-/

open Polynomial IsLocalRing

namespace SectionConjecture.Standard.EtaleLocalization

/-! ### Integrally closed local domains over a valuation ring -/

/-- **Units of an integrally closed domain, seen by a valuation.** Let `R` be an integrally closed
domain over `A`, with field of fractions `L` algebraic over a field `K`, and let `V` be a valuation
subring of an extension `N` of `L`, with valuation `v`. Suppose that `V ∩ K = A`, and that every
`r ∈ R` with `v(r) = 1` is a unit of `R`. Then every `x ∈ L` with `v(x) = 1` is a unit of `R`.

Indeed `x = b / s` with `b` and `s` integral over `A` and `v(s) = 1`, by
`FundamentalInequality.exists_mul_eq`; so `b` and `s` are units of `R`. -/
theorem exists_unit_algebraMap_eq {A R K L N : Type*} [CommRing A] [CommRing R]
    [IsIntegrallyClosed R] [Algebra A R] [Field K] [Field L] [Field N] [Algebra A K]
    [FaithfulSMul A K] [Algebra R L] [IsFractionRing R L] [Algebra K L] [Algebra A L]
    [IsScalarTower A R L] [IsScalarTower A K L] [Algebra.IsAlgebraic K L] (V : ValuationSubring N)
    (κ : K →+* N) (ι : L →+* N) (hι : ι.comp (algebraMap K L) = κ)
    (hK : ∀ x : K, κ x ∈ V ↔ ∃ a : A, algebraMap A K a = x)
    (hR : ∀ r : R, V.valuation (ι (algebraMap R L r)) = 1 → IsUnit r)
    {x : L} (hx : V.valuation (ι x) = 1) : ∃ u : Rˣ, algebraMap R L u = x := by
  let W : ValuationSubring K := V.comap κ
  let w : ValuationSubring L := V.comap ι
  have hw : w.comap (algebraMap K L) = W := by rw [ValuationSubring.comap_comap, hι]
  have hwV : w.valuation.IsEquiv (V.valuation.comap ι) := Valuation.isEquiv_of_val_le_one fun z ↦ by
    rw [w.valuation_le_one_iff, Valuation.comap_apply, V.valuation_le_one_iff,
      ValuationSubring.mem_comap]
  let _ : Algebra W L := ((algebraMap K L).comp W.subtype).toAlgebra
  have : IsScalarTower W K L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  -- `A` is the valuation ring `W = V ∩ K`, so elements of `L` integral over `W` lie in `R`
  let e : A ≃+* W := RingEquiv.ofBijective
    ((algebraMap A K).codRestrict W.toSubring fun a ↦ (hK _).mpr ⟨a, rfl⟩)
    ⟨fun a b h ↦ FaithfulSMul.algebraMap_injective A K (congrArg Subtype.val h), fun z ↦ by
      obtain ⟨a, ha⟩ := (hK z).mp z.2
      exact ⟨a, Subtype.ext ha⟩⟩
  have he : ∀ z : W, algebraMap A K (e.symm z) = z := fun z ↦
    congrArg Subtype.val (e.apply_symm_apply z)
  have hint : ∀ s : L, IsIntegral W s → ∃ r : R, algebraMap R L r = s := fun s hs ↦
    IsIntegrallyClosed.isIntegral_iff.mp
      (hs.map_of_comp_eq ((algebraMap A R).comp (e.symm : W →+* A)) (.id L) (RingHom.ext fun z ↦ by
        change algebraMap R L (algebraMap A R (e.symm z)) = algebraMap K L z
        rw [← IsScalarTower.algebraMap_apply A R L, IsScalarTower.algebraMap_apply A K L, he]))
  -- `x = b / s` with `b` and `s` integral over `W`
  obtain ⟨s, b, hs, hb, hvs, hxs⟩ := FundamentalInequality.exists_mul_eq hw
    (x := x) ((V.valuation_le_one_iff _).mp hx.le)
  have hvs' : V.valuation (ι s) = 1 := hwV.eq_one_iff_eq_one.mp hvs
  obtain ⟨s, rfl⟩ := hint s hs
  obtain ⟨b, rfl⟩ := hint b hb
  obtain ⟨s, rfl⟩ := hR s hvs'
  obtain ⟨b, rfl⟩ := hR b (by rw [← hxs, map_mul, map_mul, hx, hvs', one_mul])
  refine ⟨b * s⁻¹, ?_⟩
  rw [Units.val_mul, map_mul, ← hxs, mul_assoc, ← map_mul, Units.mul_inv, map_one, mul_one]

/-- **An integrally closed local domain with an étale generator has the values of `A`.** Let
`A → R` be a local homomorphism from a valuation ring to an integrally closed local domain, such
that the extension `L / K` of the fields of fractions is finite and separable. Suppose that
`L = K(θ)`, where `θ ∈ R` is a root of a monic `f ∈ A[X]` and `f'(θ)` is a unit of `R`. Then every
nonzero element of `R` is a unit of `R` times the image of an element of `A`. -/
theorem exists_eq_unit_mul_algebraMap {A R K L : Type*} [CommRing A] [IsDomain A] [ValuationRing A]
    [CommRing R] [IsLocalRing R] [IsIntegrallyClosed R] [Algebra A R]
    [IsLocalHom (algebraMap A R)] [Field K] [Algebra A K] [IsFractionRing A K] [Field L]
    [Algebra R L] [IsFractionRing R L] [Algebra K L] [Algebra A L] [IsScalarTower A R L]
    [IsScalarTower A K L] [FiniteDimensional K L] [Algebra.IsSeparable K L] {f : A[X]}
    (hf : f.Monic) {θ : R} (hθ : IntermediateField.adjoin K {algebraMap R L θ} = ⊤)
    (hfθ : aeval θ f = 0) (hder : IsUnit (aeval θ (derivative f))) {y : R} (hy : y ≠ 0) :
    ∃ (a : A) (u : Rˣ), y = u * algebraMap A R a := by
  -- a valuation subring `V` of a separable closure `N` of `K` that dominates `R`
  let N := SeparableClosure K
  let ι : L →ₐ[K] N := IsSepClosed.lift
  obtain ⟨V, hRV, hloc⟩ := exists_factor_valuationRing ((ι : L →+* N).comp (algebraMap R L))
  let φ : R →+* V := ((ι : L →+* N).comp (algebraMap R L)).codRestrict V.toSubring hRV
  have : IsLocalHom φ := hloc
  have hunit : ∀ r : R, V.valuation (ι (algebraMap R L r)) = 1 ↔ IsUnit r := fun r ↦
    (V.valuation_eq_one_iff (φ r)).symm.trans (isUnit_map_iff φ r)
  have hAR : ∀ a : A, algebraMap K N (algebraMap A K a) = ι (algebraMap R L (algebraMap A R a)) :=
    fun a ↦ by
      rw [← IsScalarTower.algebraMap_apply A R L, IsScalarTower.algebraMap_apply A K L,
        AlgHom.commutes]
  have hAV : ∀ a : A, algebraMap K N (algebraMap A K a) ∈ V := fun a ↦ hAR a ▸ hRV _
  -- `V ∩ K = A`
  have hK : ∀ x : K, algebraMap K N x ∈ V ↔ ∃ a : A, algebraMap A K a = x := fun x ↦ by
    refine ⟨fun hx ↦ ?_, fun ⟨a, ha⟩ ↦ ha ▸ hAV a⟩
    obtain ⟨a, ha⟩ | ⟨a, ha⟩ := ValuationRing.isInteger_or_isInteger A x
    · exact ⟨a, ha⟩
    · rcases eq_or_ne x 0 with rfl | hx0
      · exact ⟨0, map_zero _⟩
      have hau : IsUnit a := by
        refine isUnit_of_map_unit (algebraMap A R) a ((hunit _).mp ?_)
        rw [← hAR, ha]
        refine le_antisymm ((V.valuation_le_one_iff _).mpr (ha ▸ hAV a)) ?_
        rw [map_inv₀, map_inv₀]
        exact (one_le_inv₀ ((Valuation.pos_iff _).mpr ((_root_.map_ne_zero _).mpr hx0))).mpr
          ((V.valuation_le_one_iff _).mpr hx)
      obtain ⟨a, rfl⟩ := hau
      exact ⟨↑a⁻¹, by rw [← inv_inj, ← ha, ← map_units_inv, inv_inv]⟩
  -- an element `a ∈ A` with the value of `y`
  have hy' : ι (algebraMap R L y) ≠ 0 :=
    (_root_.map_ne_zero ι).mpr ((map_ne_zero_iff _ (IsFractionRing.injective R L)).mpr hy)
  have hvy : V.valuation (ι (algebraMap R L y)) ≠ 0 := (Valuation.ne_zero_iff _).mpr hy'
  obtain ⟨b, hb⟩ := EtaleValueGroup.exists_valuation_algebraMap_eq V hAV hf hθ
    (by rw [aeval_algebraMap_apply, hfθ, map_zero]) ι
    (by rw [aeval_algebraMap_apply]; exact (hunit _).mpr hder)
    ((_root_.map_ne_zero ι).mp hy')
  obtain ⟨a, rfl⟩ := (hK b).mp (by
    rw [← V.valuation_le_one_iff, hb, V.valuation_le_one_iff]
    exact hRV y)
  have ha0 : algebraMap A L a ≠ 0 := fun h ↦ hvy (by
    rw [← hb, hAR, ← IsScalarTower.algebraMap_apply A R L, h, map_zero, map_zero])
  -- `y / a` is a unit of `R`
  obtain ⟨u, hu⟩ := exists_unit_algebraMap_eq V (algebraMap K N) ι ι.comp_algebraMap hK
    (fun r ↦ (hunit r).mp) (x := algebraMap R L y / algebraMap A L a) (by
      change V.valuation (ι _) = 1
      rw [map_div₀, map_div₀, IsScalarTower.algebraMap_apply A R L, ← hAR, hb, div_self hvy])
  refine ⟨a, u, IsFractionRing.injective R L ?_⟩
  rw [map_mul, hu, ← IsScalarTower.algebraMap_apply A R L, div_mul_cancel₀ _ ha0]

/-- **Values in `A` make a valuation ring.** If every nonzero element of a domain `R` over a
valuation ring `A` is a unit of `R` times the image of an element of `A`, then `R` is a valuation
ring: of two elements of `A`, one divides the other. -/
theorem valuationRing_of_forall_exists_eq_unit_mul {A R : Type*} [CommRing A] [IsDomain A]
    [ValuationRing A] [CommRing R] [IsDomain R] [Algebra A R]
    (h : ∀ y : R, y ≠ 0 → ∃ (a : A) (u : Rˣ), y = u * algebraMap A R a) : ValuationRing R := by
  refine ValuationRing.iff_dvd_total.mpr ⟨fun x y ↦ ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · exact .inr (dvd_zero y)
  rcases eq_or_ne y 0 with rfl | hy
  · exact .inl (dvd_zero x)
  obtain ⟨a, u, rfl⟩ := h x hx
  obtain ⟨b, w, rfl⟩ := h y hy
  simp only [Units.mul_left_dvd, Units.dvd_mul_left]
  exact (ValuationRing.dvd_total a b).imp (map_dvd _) (map_dvd _)

/-! ### The localization of an étale algebra -/

section Etale

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] [Algebra.Etale A B] (q : Ideal B)
  [q.IsPrime]

/-- If `B` is étale over a domain `A` and `q` is a prime of `B`, then `A → B_q` is injective: `B_q`
is flat over `A` and not zero. -/
theorem algebraMap_injective [IsDomain A] :
    Function.Injective (algebraMap A (Localization.AtPrime q)) := by
  have : Module.Flat B (Localization.AtPrime q) := IsLocalization.flat _ q.primeCompl
  have : Module.Flat A (Localization.AtPrime q) := .trans A B _
  exact FaithfulSMul.algebraMap_injective A _

section FractionField

variable (K L : Type*) [Field K] [Algebra A K] [Field L] [Algebra (Localization.AtPrime q) L]
  [IsFractionRing (Localization.AtPrime q) L] [Algebra K L] [Algebra A L]
  [IsScalarTower A (Localization.AtPrime q) L] [IsScalarTower A K L]

include A q in
/-- **The field of fractions of `B_q` is finite and separable over `K`.** Let `B` be étale over
`A`, `q` a prime of `B` and `L` the field of fractions of `B_q`. If `A → L` factors through a field
`K`, then `L / K` is finite and separable, because it is formally unramified and essentially of
finite type. -/
theorem finite_isSeparable : FiniteDimensional K L ∧ Algebra.IsSeparable K L := by
  let R := Localization.AtPrime q
  have : Algebra.FormallyUnramified B R := .of_isLocalization q.primeCompl
  have : Algebra.FormallyUnramified A R := .comp A B R
  have : Algebra.FormallyUnramified R L := .of_isLocalization (nonZeroDivisors R)
  have : Algebra.FormallyUnramified A L := .comp A R L
  have : Algebra.FormallyUnramified K L := .of_restrictScalars A K L
  have : Algebra.EssFiniteType R L := .of_isLocalization L (nonZeroDivisors R)
  have : Algebra.EssFiniteType A R := .comp A B R
  have : Algebra.EssFiniteType A L := .comp A R L
  have : Algebra.EssFiniteType K L := .of_comp A K L
  exact ⟨Algebra.FormallyUnramified.finite_of_free K L,
    Algebra.FormallyUnramified.isSeparable K L⟩

/-- **An étale generator.** Let `B` be étale over `A`, `q` a prime of `B` and `L` the field of
fractions of `B_q`, and suppose that `A → L` factors through a field `K`. Then `L = K(θ)` for some
`θ ∈ B_q` that is a root of a monic `f ∈ A[X]` with `f'(θ)` a unit of `B_q`.

This is the local structure of étale algebras (Stacks, Tag 00UE): for some `g ∉ q`, the algebra
`B[1/g]` is a localization of `A[X]/(f)` in which `f'` is invertible. -/
theorem exists_generator : ∃ (f : A[X]) (θ : Localization.AtPrime q), f.Monic ∧ aeval θ f = 0 ∧
    IsUnit (aeval θ (derivative f)) ∧
    IntermediateField.adjoin K {algebraMap (Localization.AtPrime q) L θ} = ⊤ := by
  let R := Localization.AtPrime q
  have : Algebra.FormallyEtale B R := .of_isLocalization q.primeCompl
  have : Algebra.IsEtaleAt A q := Algebra.FormallyEtale.comp A B R
  obtain ⟨g, hgq, hg⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := A) q
  obtain ⟨P⟩ := hg.nonempty_standardEtalePresentation
  let φ : Localization.Away g →ₐ[B] R := IsLocalization.liftAlgHom (M := .powers g)
    (f := Algebra.ofId B R) fun s ↦ IsLocalization.map_units R
      (⟨s, Submonoid.powers_le.mpr hgq s.2⟩ : q.primeCompl)
  have hmap := P.hasMap.map (φ.restrictScalars A)
  refine ⟨P.f, φ P.x, P.monic_f, hmap.1, hmap.isUnit_derivative_f, ?_⟩
  set F := IntermediateField.adjoin K {algebraMap R L (φ P.x)}
  -- `F` contains the values at `θ` of the polynomials over `A`, then the images of `B` and `R`
  have hpoly : ∀ p : A[X], algebraMap R L (φ (aeval P.x p)) ∈ F := fun p ↦ by
    have h : algebraMap R L (φ (aeval P.x p)) =
        aeval (algebraMap R L (φ P.x)) (p.map (algebraMap A K)) := by
      rw [aeval_map_algebraMap, aeval_algebraMap_apply]
      exact congrArg _ (aeval_algHom_apply (φ.restrictScalars A) P.x p).symm
    rw [h]
    exact IntermediateField.algebra_adjoin_le_adjoin K _ (aeval_mem_adjoin_singleton K _)
  have hB : ∀ b : B, algebraMap R L (algebraMap B R b) ∈ F := fun b ↦ by
    obtain ⟨p, n, hp⟩ := P.exists_mul_aeval_x_g_pow_eq_aeval_x (algebraMap B _ b)
    have h := congrArg (fun z ↦ algebraMap R L (φ z)) hp
    simp only [map_mul, map_pow, AlgHom.commutes] at h
    have hg0 : algebraMap R L (φ (aeval P.x P.g)) ≠ 0 :=
      ((P.hasMap.2.map φ).map (algebraMap R L)).ne_zero
    rw [← eq_div_iff (pow_ne_zero n hg0)] at h
    rw [h]
    exact div_mem (hpoly p) (pow_mem (hpoly _) n)
  have hR : ∀ r : R, algebraMap R L r ∈ F := fun r ↦ by
    obtain ⟨b, s, rfl⟩ := IsLocalization.exists_mk'_eq q.primeCompl r
    have hs0 : algebraMap R L (algebraMap B R s) ≠ 0 :=
      ((IsLocalization.map_units R s).map (algebraMap R L)).ne_zero
    rw [← mul_div_cancel_right₀ (algebraMap R L (IsLocalization.mk' R b s)) hs0, ← map_mul,
      IsLocalization.mk'_spec]
    exact div_mem (hB b) (hB s)
  refine eq_top_iff.mpr fun z _ ↦ ?_
  obtain ⟨r, s, -, rfl⟩ := IsFractionRing.div_surjective (A := R) z
  exact div_mem (hR r) (hR s)

end FractionField

/-- **The values of an étale algebra over a valuation ring.** Let `A` be a valuation ring, `B` an
étale `A`-algebra and `q` a prime of `B` over the maximal ideal of `A`. Then every nonzero element
of `B_q` is a unit of `B_q` times the image of an element of `A` (Stacks, Tag 0ASJ: the extension
`A ⊂ B_q` is weakly unramified). The proof is described at the top of this file. -/
theorem exists_eq_unit_mul_of_etale [IsDomain A] [ValuationRing A]
    (hq : q.comap (algebraMap A B) = maximalIdeal A) {y : Localization.AtPrime q} (hy : y ≠ 0) :
    ∃ (a : A) (u : (Localization.AtPrime q)ˣ), y = u * algebraMap A _ a := by
  let R := Localization.AtPrime q
  obtain ⟨_, _⟩ := OAI.NumberTheory.Transcendence.Shared.normal_stalk_of_smooth A q
  let K := FractionRing A
  let L := FractionRing R
  have : FaithfulSMul A R := (faithfulSMul_iff_algebraMap_injective A R).mpr
    (algebraMap_injective q)
  have : FaithfulSMul A L := .trans A R L
  let _ : Algebra K L := FractionRing.liftAlgebra A L
  have : IsScalarTower A K L := FractionRing.isScalarTower_liftAlgebra A L
  have : IsLocalHom (algebraMap A R) := ⟨fun a ha ↦ by
    rw [IsScalarTower.algebraMap_apply A B R, IsLocalization.AtPrime.isUnit_to_map_iff R q] at ha
    by_contra h
    have h' : a ∈ q.comap (algebraMap A B) := by rwa [hq]
    exact ha h'⟩
  obtain ⟨_, _⟩ := finite_isSeparable (A := A) q K L
  obtain ⟨f, θ, hf, hfθ, hder, hθ⟩ := exists_generator (A := A) q K L
  exact exists_eq_unit_mul_algebraMap (K := K) (L := L) hf hθ hfθ hder hy

end Etale

end SectionConjecture.Standard.EtaleLocalization
