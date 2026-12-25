import OAI.NumberTheory.Transcendence.Curves.Cover.Defs
import SectionConjecture.Curves.LineInertia
import SectionConjecture.Curves.TauCetiPlaces
import SectionConjecture.PartI.InertiaProlongation
import TauCeti.FieldTheory.FunctionField.Place.Degree

/-!
# Choosing the affine line and lifting inertia to the algebraic closure
-/

namespace SectionConjecture.Standard.PuncturedLine

open Polynomial
open scoped BigOperators

open OAI.NumberTheory.Transcendence.Curves in
/-- Removing the finite images of the prescribed places, and infinity, gives a punctured
affine line whose coordinate ring is contained in none of their valuation rings. -/
theorem exists_line_of_places {T : Type} [Field T] [Algebra ℂ T]
    (e : T ≃ₐ[ℂ] RatFunc ℂ) (S : Set (Place ℂ T)) (hS : S.Finite) :
    ∃ (L : Line ℂ) (A : Algebra L.R T), letI := A
      IsFractionRing L.R T ∧ IsScalarTower ℂ L.R T ∧
        (L.poles (RingHom.id ℂ)).card ≤ S.ncard ∧
        ∀ P ∈ S, ¬ ∀ r : L.R, algebraMap L.R T r = 0 ∨ 0 ≤ P.ord (algebraMap L.R T r) := by
  classical
  let : Algebra ℂ[X] T :=
    (e.symm.toRingHom.comp (algebraMap ℂ[X] (RatFunc ℂ))).toAlgebra
  have he (f : ℂ[X]) : e (algebraMap ℂ[X] T f) = algebraMap ℂ[X] (RatFunc ℂ) f :=
    e.apply_symm_apply _
  have : IsFractionRing ℂ[X] T :=
    IsFractionRing.of_algEquiv { e.symm.toRingEquiv with commutes' := fun _ ↦ rfl }
  have : IsScalarTower ℂ ℂ[X] T := IsScalarTower.of_algebraMap_eq fun c ↦ by
    apply e.injective
    rw [he, e.commutes, ← IsScalarTower.algebraMap_apply ℂ ℂ[X] (RatFunc ℂ)]
  have hroot (P : Place ℂ T) : ∃ a : ℂ, 0 ≤ P.ord (algebraMap ℂ[X] T X) →
      0 < P.ord (algebraMap ℂ[X] T (X - C a)) := by
    by_cases h : 0 ≤ P.ord (algebraMap ℂ[X] T X)
    · let Q := Place.tauCetiEquiv e P
      have hQ : (algebraMap ℂ[X] (RatFunc ℂ)) X ∈ Q.integers := by
        rw [Q.mem_integers_iff_ord_nonneg, ← he, Place.ord_tauCetiEquiv]
        exact h
      let := Q.finiteDimensional_residueField (TauCeti.IsFunctionField.ratFunc ℂ)
      have hd : Q.degree = 1 := Q.degree_eq_one_of_isAlgClosed_of_isIntegral
      obtain ⟨a, ha⟩ := Q.degree_eq_one_iff_forall_exists_valuation_sub_lt_one.mp hd _ hQ
      have ha' : Q.valuation (algebraMap ℂ[X] (RatFunc ℂ) (X - C a)) < 1 := by
        rw [map_sub, ← Polynomial.algebraMap_eq,
          ← IsScalarTower.algebraMap_apply ℂ ℂ[X] (RatFunc ℂ)]
        exact ha
      refine ⟨a, fun _ ↦ ?_⟩
      rw [← Place.ord_tauCetiEquiv e, he]
      exact (Q.valuation_lt_one_iff_ord_pos
        (by simpa using (RatFunc.algebraMap_injective ℂ).ne (X_sub_C_ne_zero a))).mp ha'
    · exact ⟨0, fun h' ↦ (h h').elim⟩
  choose a ha using hroot
  let s := hS.toFinset.image a
  let L := Line.punctured s
  have hle := powers_le_nonZeroDivisors_of_noZeroDivisors L.ne
  let : Algebra L.R T :=
    IsLocalization.localizationAlgebraOfSubmonoidLe L.R T _ _ hle
  have : IsScalarTower ℂ[X] L.R T :=
    IsLocalization.localization_isScalarTower_of_submonoid_le L.R T _ _ hle
  have hpoly (f : ℂ[X]) : algebraMap L.R T (algebraMap ℂ[X] L.R f) = algebraMap ℂ[X] T f :=
    (IsScalarTower.algebraMap_apply ℂ[X] L.R T f).symm
  have hcard : (L.poles (RingHom.id ℂ)).card ≤ S.ncard := by
    have hsub : L.poles (RingHom.id ℂ) ⊆ s := by
      intro z hz
      have hp := (L.mem_poles _ _).mp hz
      change (∏ x ∈ s, (X - C x)).eval₂ (RingHom.id ℂ) z = 0 at hp
      simp only [Polynomial.eval₂_id, Polynomial.eval_prod, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, Finset.prod_eq_zero_iff, sub_eq_zero] at hp
      obtain ⟨x, hx, rfl⟩ := hp
      exact hx
    exact (Finset.card_le_card hsub).trans
      ((Finset.card_image_le (s := hS.toFinset) (f := a)).trans_eq
        (Set.ncard_eq_toFinset_card S hS).symm)
  refine ⟨L, inferInstance, IsFractionRing.isFractionRing_of_isLocalization _ L.R T hle,
    IsScalarTower.to₁₃₄ ℂ ℂ[X] L.R T, hcard, ?_⟩
  intro P hP h
  have hnonneg (r : L.R) : 0 ≤ P.ord (algebraMap L.R T r) :=
    (h r).elim (fun hr ↦ by rw [hr, P.ord_zero]) id
  have hX : 0 ≤ P.ord (algebraMap ℂ[X] T X) :=
    hpoly X ▸ hnonneg (algebraMap ℂ[X] L.R X)
  let r := algebraMap ℂ[X] L.R (X - C (a P))
  have hdvd : X - C (a P) ∣ L.d :=
    Finset.dvd_prod_of_mem (fun z ↦ X - C z)
      (Finset.mem_image_of_mem a (hS.mem_toFinset.mpr hP))
  have hr : IsUnit r :=
    isUnit_of_dvd_unit (map_dvd (algebraMap ℂ[X] L.R) hdvd) L.d_unit
  obtain ⟨q, hq⟩ := isUnit_iff_dvd_one.mp hr
  have hmul : algebraMap L.R T r * algebraMap L.R T q = 1 := by
    rw [← map_mul, ← hq, map_one]
  have hn := mul_ne_zero_iff.mp (hmul.symm ▸ (one_ne_zero : (1 : T) ≠ 0))
  have hp : 0 < P.ord (algebraMap L.R T r) := by
    rw [show algebraMap L.R T r = algebraMap ℂ[X] T (X - C (a P)) from hpoly _]
    exact ha P hX
  have hm := P.ord_mul hn.1 hn.2
  rw [hmul, ← map_one (algebraMap ℂ T), P.ord_algebraMap] at hm
  have hb := hnonneg q
  omega

/-- On an affine open disjoint from the excluded places, inertia in the finite
extension is trivial by lifting it to the algebraic closure. -/
theorem inertia_trivial (R T M : Type) [CommRing R] [Field T] [Field M]
    [Algebra ℂ R] [Algebra ℂ T] [Algebra R T] [IsScalarTower ℂ R T]
    [Algebra T M] [IsAlgClosure T M] (hT : IsCurveFunctionField ℂ T)
    (S : Set (Place ℂ T)) (E : IntermediateField T M) [FiniteDimensional T E]
    [IsGalois T E] [Algebra R E] [IsScalarTower R T E]
    (hS : ∀ P ∈ S, ¬ ∀ r : R, algebraMap R T r = 0 ∨ 0 ≤ P.ord (algebraMap R T r))
    (hE : inertiaSetOverPlaces M Sᶜ ⊆ E.fixingSubgroup)
    (V : ValuationSubring E) (hR : ∀ r : R, algebraMap R E r ∈ V) (hne : V ≠ ⊤)
    (σ : Gal(E / T)) (hσV : ∀ x : E, σ x ∈ V ↔ x ∈ V)
    (hσr : ∀ x : V, V.valuation (σ x.val - x.val) < 1) : σ = 1 := by
  have : CharZero T := charZero_of_injective_algebraMap (algebraMap ℂ T).injective
  have : IsAlgClosed M := IsAlgClosure.isAlgClosed T
  have : IsAlgClosure E M := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := T) E⟩
  have := hT.isFunctionField
  let U := V.comap (algebraMap T E)
  have hU : U ≠ ⊤ := by
    intro ht
    let Q₀ : WeilCurves.FunctionField.Place T E :=
      ⟨V, hne, fun c ↦ (ht ▸ trivial : c ∈ U)⟩
    exact hne (top_unique fun x _ ↦ Q₀.mem_of_isIntegral (Algebra.IsIntegral.isIntegral x))
  have hr (r : R) : algebraMap R T r ∈ U := by
    change algebraMap T E (algebraMap R T r) ∈ V
    rw [← IsScalarTower.algebraMap_apply R T E]
    exact hR r
  let Q : WeilCurves.FunctionField.Place ℂ T :=
    ⟨U, hU, fun c ↦ by rw [IsScalarTower.algebraMap_apply ℂ R T]; exact hr _⟩
  let P := Place.ofWC Q
  have hp (x : T) : x ∈ U ↔ x = 0 ∨ 0 ≤ P.ord x := Q.mem_iff_ord_nonneg
  have hPS : P ∈ Sᶜ := fun h ↦ hS P h fun r ↦ (hp _).mp (hr r)
  have hs : Function.Surjective (AlgEquiv.restrictNormalHom E : Gal(M / T) →* Gal(E / T)) :=
    AlgEquiv.restrictNormalHom_surjective M
  obtain ⟨τ, hτ⟩ := hs σ
  have hτσ (x : E) : τ (algebraMap E M x) = algebraMap E M (σ x) := by
    rw [← hτ]
    exact (τ.restrictNormal_commutes E x).symm
  obtain ⟨W, g, hw, hg, he⟩ :=
    PartI.exists_inertia_lift_of_valuation τ σ hτσ V hσV hσr
  have hW (x : T) : algebraMap T M x ∈ W ↔ x = 0 ∨ 0 ≤ P.ord x := by
    rw [IsScalarTower.algebraMap_apply T E M]
    change algebraMap T E x ∈ W.comap (algebraMap E M) ↔ _
    rw [hw]
    exact hp x
  have hfix := hE ⟨W, P, hPS, hW, g, hg, rfl⟩
  refine AlgEquiv.ext fun x ↦ (algebraMap E M).injective ?_
  rw [← he]
  exact (IntermediateField.mem_fixingSubgroup_iff E _).mp hfix _ x.property

end SectionConjecture.Standard.PuncturedLine
