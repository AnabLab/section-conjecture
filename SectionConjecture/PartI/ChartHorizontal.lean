import SectionConjecture.PartI.MetroResidueDisk
import OAI.NumberTheory.Transcendence.Shared.SmoothNormal
import Mathlib.RingTheory.Localization.AsSubring
import OAI.NumberTheory.Transcendence.Deep.RZ.Place
import TauCeti.FieldTheory.FunctionField.Place.OfValuationSubring

/-!
# Testing regularity after inverting the constants

The horizontal step of `mem_localSubring_of_forall_ord_nonneg` (draft §3,
`metrodisks.tex`, lines 62–80). The chart localization with all constants inverted is
normal. A valuation ring witnessing failure of membership in it defines a place.
Refining that valuation on its residue field puts the place in the tube of the chart point.
-/

open scoped nonZeroDivisors

namespace SectionConjecture

/-- Inverting the nonzero constants in the chart localization gives an integrally
closed subring of the function field with denominators from the chart and the base. -/
theorem exists_normal_subring_of_chart {F S : Type} [Field F] [CommRing S] {p : ℕ}
    [Fact p.Prime] [Algebra ℂ_[p] F] [IsDomain S] [Algebra (PadicComplexInt p) S]
    [Algebra.Smooth (PadicComplexInt p) S]
    (A : Subring F) (ι : S →+* F) (ψ : S →ₐ[PadicComplexInt p] κ p)
    (hι : Function.Injective ι)
    (hι𝒪 : ∀ a : PadicComplexInt p, ι (algebraMap _ S a) = algebraMap ℂ_[p] F a)
    (hR : (A : Set F) = {g | ∃ a s : S, ψ s ≠ 0 ∧ g * ι s = ι a})
    (V : ValuationSubring F) (hV : ∀ g ∈ V, ∃ a s : S, s ≠ 0 ∧ g * ι s = ι a) :
    ∃ T : Subring F, IsIntegrallyClosedIn T F ∧ A ≤ T ∧
      (∀ a : ℂ_[p], algebraMap ℂ_[p] F a ∈ T) ∧
      ∀ g ∈ T, ∃ (a s : S) (c : PadicComplexInt p),
        ψ s ≠ 0 ∧ c ≠ 0 ∧ g * ι s * ι (algebraMap _ S c) = ι a := by
  let : Algebra S F := ι.toAlgebra
  have : FaithfulSMul S F := (faithfulSMul_iff_algebraMap_injective S F).mpr hι
  have hιne {s : S} (hs : s ≠ 0) : ι s ≠ 0 := (map_ne_zero_iff ι hι).mpr hs
  have : IsFractionRing S F := by
    refine IsFractionRing.of_field S F fun g ↦ ?_
    obtain hg | hg := V.mem_or_inv_mem g
    · obtain ⟨a, s, hs, h⟩ := hV g hg
      exact ⟨a, s, ((div_eq_iff (hιne hs)).mpr h.symm).symm⟩
    · by_cases hg0 : g = 0
      · exact ⟨0, 1, by simp [hg0]⟩
      obtain ⟨a, s, hs, h⟩ := hV g⁻¹ hg
      have ha : ι a ≠ 0 := h ▸ mul_ne_zero (inv_ne_zero hg0) (hιne hs)
      have he := congrArg (g * ·) h
      rw [← mul_assoc, mul_inv_cancel₀ hg0, one_mul] at he
      exact ⟨s, a, ((div_eq_iff ha).mpr he).symm⟩
  let R := PadicComplexInt p
  let P := RingHom.ker ψ.toRingHom
  have : P.IsPrime := RingHom.ker_isPrime _
  let M := P.primeCompl ⊔ (nonZeroDivisors R).map (algebraMap R S)
  have hRS : Function.Injective (algebraMap R S) := by
    intro a b hab
    apply Subtype.ext
    apply (algebraMap ℂ_[p] F).injective
    rw [← hι𝒪 a, ← hι𝒪 b, hab]
  have hM : M ≤ nonZeroDivisors S := by
    refine sup_le (le_nonZeroDivisors_of_noZeroDivisors ?_)
      (map_le_nonZeroDivisors_of_injective _ hRS le_rfl)
    exact fun h0 ↦ h0 (Ideal.zero_mem _)
  let C := Localization.subalgebra.ofField F M hM
  have : IsIntegrallyClosed S :=
    OAI.NumberTheory.Transcendence.Shared.isIntegrallyClosed_of_smooth (PadicComplexInt p) S
  have hC : IsIntegrallyClosed C := isIntegrallyClosed_of_isLocalization C M hM
  have hmem (g : F) : g ∈ C.toSubring ↔ ∃ a s : S, s ∈ M ∧ g * ι s = ι a := by
    have hfrac : g ∈ C.toSubring ↔ ∃ (a s : S) (_ : s ∈ M), g = ι a * (ι s)⁻¹ := by
      rfl
    rw [hfrac]
    refine ⟨?_, ?_⟩
    · rintro ⟨a, s, hs, hg⟩
      refine ⟨a, s, hs, ?_⟩
      rw [hg, ← div_eq_mul_inv, div_mul_cancel₀ _ (hιne (nonZeroDivisors.ne_zero (hM hs)))]
    · rintro ⟨a, s, hs, hg⟩
      refine ⟨a, s, hs, ?_⟩
      rw [← div_eq_mul_inv, eq_comm, div_eq_iff (hιne (nonZeroDivisors.ne_zero (hM hs)))]
      exact hg.symm
  have hclosed : IsIntegrallyClosedIn C F :=
    (isIntegrallyClosed_iff_isIntegrallyClosedIn F).mp hC
  have hleft : P.primeCompl ≤ M := le_sup_left
  have hright : (nonZeroDivisors R).map (algebraMap R S) ≤ M := le_sup_right
  refine ⟨C.toSubring, hclosed, ?_, ?_, ?_⟩
  · intro g hg
    have hg' : g ∈ (A : Set F) := hg
    rw [hR] at hg'
    obtain ⟨a, s, hs, h⟩ := hg'
    exact (hmem g).mpr ⟨a, s, hleft hs, h⟩
  · intro g
    obtain ⟨b, c, hc, h⟩ := IsFractionRing.div_surjective (PadicComplexInt p) (g : ℂ_[p])
    refine (hmem _).mpr ⟨algebraMap R S b, algebraMap R S c, hright ⟨c, hc, rfl⟩, ?_⟩
    change (b : ℂ_[p]) / (c : ℂ_[p]) = g at h
    have hc0 : (c : ℂ_[p]) ≠ 0 := fun h0 ↦ (nonZeroDivisors.ne_zero hc) (Subtype.ext h0)
    have he : g * (c : ℂ_[p]) = (b : ℂ_[p]) := ((div_eq_iff hc0).mp h).symm
    rw [hι𝒪, hι𝒪, ← map_mul, he]
  · intro g hg
    obtain ⟨a, d, hd, he⟩ := (hmem g).mp hg
    obtain ⟨s, hs, _, ⟨c, hc, rfl⟩, rfl⟩ := Submonoid.mem_sup.mp hd
    exact ⟨a, s, c, hs, nonZeroDivisors.ne_zero hc, by simpa only [map_mul, mul_assoc] using he⟩

end SectionConjecture

open IsLocalRing
open OAI.NumberTheory.Transcendence

namespace SectionConjecture

/-- The subring given by fractions regular at a chart point is local, and the
map from the base valuation ring to it is local. -/
theorem isLocalRing_and_exists_localHom_of_chart {p : ℕ} [Fact p.Prime] {F S : Type}
    [Field F] [Algebra ℂ_[p] F] [CommRing S] [Algebra (PadicComplexInt p) S]
    (A : Subring F) (ι : S →+* F) (ψ : S →ₐ[PadicComplexInt p] κ p)
    (hι : Function.Injective ι)
    (hι𝒪 : ∀ a : PadicComplexInt p, ι (algebraMap _ S a) = algebraMap ℂ_[p] F a)
    (hR : (A : Set F) = {g | ∃ a s : S, ψ s ≠ 0 ∧ g * ι s = ι a}) :
    IsLocalRing A ∧ ∃ i : PadicComplexInt p →+* A,
      (∀ a, (i a : F) = algebraMap ℂ_[p] F a) ∧ IsLocalHom i := by
  let P := RingHom.ker ψ.toRingHom
  have : P.IsPrime := RingHom.ker_isPrime _
  have hmem (g : F) : g ∈ A ↔ ∃ a s : S, ψ s ≠ 0 ∧ g * ι s = ι a := by
    rw [← SetLike.mem_coe, hR]
    rfl
  let j : S →+* A := ι.codRestrict A fun a ↦
    (hmem _).mpr ⟨a, 1, by simp, by simp⟩
  let : Algebra S A := j.toAlgebra
  have hψ (s : P.primeCompl) : ψ s ≠ 0 := s.2
  have hloc : IsLocalization.AtPrime A P := by
    rw [IsLocalization.AtPrime, isLocalization_iff]
    refine ⟨fun s ↦ ?_, fun g ↦ ?_, fun {a b} h ↦ ?_⟩
    · have hne : ι s ≠ 0 := by
        intro h
        have hs : (s : S) = 0 := hι (h.trans (map_zero ι).symm)
        exact hψ s (by rw [hs, map_zero])
      have hinv : (ι s)⁻¹ ∈ A :=
        (hmem _).mpr ⟨1, s, hψ s, by rw [inv_mul_cancel₀ hne, map_one]⟩
      exact IsUnit.of_mul_eq_one ⟨_, hinv⟩ (Subtype.ext (mul_inv_cancel₀ hne))
    · obtain ⟨a, s, hs, h⟩ := (hmem (g : F)).mp g.2
      exact ⟨⟨a, ⟨s, hs⟩⟩, Subtype.ext h⟩
    · exact ⟨1, by rw [hι (congrArg Subtype.val h)]⟩
  let r : A →+* κ p := IsLocalization.lift (M := P.primeCompl) (S := A)
    (g := ψ.toRingHom) fun s ↦ isUnit_iff_ne_zero.mpr (hψ s)
  let i : PadicComplexInt p →+* A := j.comp (algebraMap _ S)
  have hc : r.comp i = residue (PadicComplexInt p) := by
    ext a
    change r (algebraMap S A (algebraMap (PadicComplexInt p) S a)) = residue _ a
    rw [IsLocalization.lift_eq, show ψ.toRingHom (algebraMap (PadicComplexInt p) S a) =
      algebraMap (PadicComplexInt p) (κ p) a from ψ.commutes a,
      IsLocalRing.ResidueField.algebraMap_eq]
  have : IsLocalHom (r.comp i) := hc.symm ▸ inferInstanceAs (IsLocalHom (residue _))
  exact ⟨IsLocalization.AtPrime.isLocalRing A P, i, hι𝒪, isLocalHom_of_comp i r⟩

/-- A horizontal valuation containing a local subring over the p-adic integers
has a refinement over those integers that still contains the local subring. -/
theorem exists_overInt_le_of_localSubring {p : ℕ} [Fact p.Prime] {F : Type}
    [Field F] [Algebra ℂ_[p] F] (A : Subring F) [IsLocalRing A]
    (i : PadicComplexInt p →+* A) (hi : ∀ a, (i a : F) = algebraMap ℂ_[p] F a)
    [IsLocalHom i] (Q : ValuationSubring F) (hAQ : A ≤ Q.toSubring) :
    ∃ W : OverInt p F, A ≤ W.1.toSubring ∧ W.1 ≤ Q := by
  let r : A →+* ResidueField Q := (residue Q).comp (Subring.inclusion hAQ)
  obtain ⟨U, hU, hlocal⟩ := IsLocalRing.exists_factor_valuationRing r
  let P := (RZ.Place.res U).comp (RZ.Place.res Q)
  let W := P.dom
  have hw (x : F) : x ∈ W ↔ ∃ hx : x ∈ Q, residue Q ⟨x, hx⟩ ∈ U := by
    change (∃ z, P.Maps x z) ↔ _
    simp only [P, RZ.Place.comp_maps, RZ.Place.res, RZ.Place.ofValuation_maps]
    constructor
    · rintro ⟨_, _, ⟨hx, rfl⟩, ⟨hy, rfl⟩⟩
      exact ⟨hx, hy⟩
    · rintro ⟨hx, hy⟩
      exact ⟨_, _, ⟨hx, rfl⟩, ⟨hy, rfl⟩⟩
  have hAW : A ≤ W.toSubring :=
    fun x hx ↦ (hw x).mpr ⟨hAQ hx, hU ⟨x, hx⟩⟩
  have hWQ : W ≤ Q := fun x hx ↦ ((hw x).mp hx).choose
  let v : W →+* U := ((residue Q).comp (Subring.inclusion hWQ)).codRestrict U.toSubring
    (fun x ↦ ((hw x).mp x.2).choose_spec)
  have : IsLocalHom (Subring.inclusion hAW) := by
    constructor
    intro x h
    exact hlocal.map_nonunit x (h.map v)
  let iW : PadicComplexInt p →+* W := (Subring.inclusion hAW).comp i
  have hiW : IsLocalHom iW := (Subring.inclusion hAW).isLocalHom_comp i
  exact ⟨⟨W, (RZ.local_iff (algebraMap ℂ_[p] F) iW hi).mp hiW⟩, hAW, hWQ⟩


/-- If a rational function has no pole at any place whose valuation admits a refinement
containing the chart ring, it belongs to every integrally closed overring of the chart
ring that contains the constants. -/
theorem mem_of_forall_ord_nonneg {p : ℕ} [Fact p.Prime] {F S : Type}
    [Field F] [Algebra ℂ_[p] F] [CommRing S] [Algebra (PadicComplexInt p) S]
    (hF : TauCeti.IsFunctionField ℂ_[p] F) (A : Subring F)
    (ι : S →+* F) (ψ : S →ₐ[PadicComplexInt p] κ p)
    (hι : Function.Injective ι)
    (hι𝒪 : ∀ a : PadicComplexInt p, ι (algebraMap _ S a) = algebraMap ℂ_[p] F a)
    (hR : (A : Set F) = {g | ∃ a s : S, ψ s ≠ 0 ∧ g * ι s = ι a})
    (T : Subring F) [IsIntegrallyClosedIn T F] (hAT : A ≤ T)
    (hk : ∀ a : ℂ_[p], algebraMap ℂ_[p] F a ∈ T) (g : F)
    (hQ : ∀ Q : TauCeti.Place ℂ_[p] F,
      (∃ W : OverInt p F, W.1 ≤ Q.integers ∧ A ≤ W.1.toSubring) → 0 ≤ Q.ord g) :
    g ∈ T := by
  by_contra hgt
  obtain ⟨V, hTV, hgV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hgt
  have hV : V ≠ ⊤ := fun he ↦ hgV (he ▸ trivial)
  obtain ⟨Q, hQV, -⟩ := TauCeti.Place.existsUnique_integers_eq hF
    (fun a ↦ hTV (hk a)) hV
  have hAQ : A ≤ Q.integers.toSubring := hQV.symm ▸ hAT.trans hTV
  obtain ⟨_, i, hi, _⟩ := isLocalRing_and_exists_localHom_of_chart A ι ψ hι hι𝒪 hR
  obtain ⟨W, hAW, hWQ⟩ := exists_overInt_le_of_localSubring A i hi Q.integers hAQ
  exact hgV (hQV ▸ Q.mem_integers_iff_ord_nonneg.mpr (hQ Q ⟨W, hWQ, hAW⟩))

end SectionConjecture
