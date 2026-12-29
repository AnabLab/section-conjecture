import SectionConjecture.PartI.PointSectionSurj
import SectionConjecture.Standard.PuncturedLineSpecialize
import SectionConjecture.Standard.RatFuncConstantExtension

/-!
# Finite specialization of an extension of a rational function field

This file completes the finite specialization step in the proof of Landesman, *Invariance of the
tame fundamental group under base change between algebraically closed fields*, Essential Number
Theory 3 (2024), Lemma 2.6 (`exists_specialization_places`). It translates the regularity
statements of `exists_specialization_ring` into statements about places, and applies them to the
coordinates and the minimal polynomials of the given elements.

Let `P₀` be a place of `k₀(X)` off the marked set. If `P₀` is the point `a ∈ k₀`, there is
`r ∈ K` such that every tracked function regular at `r` specializes to a function regular at `a`.
The place `r` is not marked: if it is defined over `k₀`, then `r = a`. If `P₀` is the point at
infinity, the place at infinity of `K(X)` has the same property.
-/

noncomputable section

namespace SectionConjecture.Standard.LineDescent

open Polynomial Polynomial.Bivariate TauCeti.Place RatFuncConstantExtension
open scoped RatFunc

section Places

variable {K T : Type} [Field K] [Field T] [Algebra K T] [Algebra K[X] T]

/-- A function in the valuation ring of the place `r` is regular at `r`. -/
theorem regFin_of_mem (e : T ≃ₐ[K] RatFunc K)
    (he : ∀ f : K[X], e (algebraMap K[X] T f) = algebraMap K[X] K⟮X⟯ f) {P : Place K T} {r : K}
    (hP : Place.tauCetiEquiv e P = adicOfIrreducible (irreducible_X_sub_C r)) {z : T}
    (hz : z ∈ P.valuationSubring) : RegFin r z := by
  have hspec : e z * algebraMap K[X] K⟮X⟯ (e z).denom = algebraMap K[X] K⟮X⟯ (e z).num :=
    ((div_eq_iff (RatFunc.algebraMap_ne_zero (e z).denom_ne_zero)).mp
      (RatFunc.num_div_denom (e z))).symm
  refine ⟨(e z).num, (e z).denom, fun h0 ↦ ?_, e.injective (by rw [map_mul, he, he, hspec])⟩
  rcases eq_or_ne z 0 with rfl | hz0
  · simp at h0
  have hez : e z ≠ 0 := (map_ne_zero e).mpr hz0
  have hord : 0 ≤ (Place.tauCetiEquiv e P).ord (e z) := by
    rw [Place.ord_tauCetiEquiv]
    exact hz.resolve_left hz0
  rw [hP] at hord
  exact absurd hord (not_le.mpr ((ord_adicOfIrreducible_neg_iff _).mpr (dvd_iff_isRoot.mpr h0)))

/-- A function regular at `r` lies in the valuation ring of the place `r`. -/
theorem mem_of_regFin (e : T ≃ₐ[K] RatFunc K)
    (he : ∀ f : K[X], e (algebraMap K[X] T f) = algebraMap K[X] K⟮X⟯ f) {P : Place K T} {r : K}
    (hP : Place.tauCetiEquiv e P = adicOfIrreducible (irreducible_X_sub_C r)) {z : T}
    (hz : RegFin r z) : z ∈ P.valuationSubring := by
  obtain ⟨n, d, hd, h⟩ := hz
  rcases eq_or_ne z 0 with rfl | hz0
  · exact zero_mem _
  have hd0 : d ≠ 0 := by rintro rfl; simp at hd
  have h' : e z * algebraMap K[X] K⟮X⟯ d = algebraMap K[X] K⟮X⟯ n := by
    rw [← he, ← he, ← h, map_mul]
  have hez : e z ≠ 0 := (map_ne_zero e).mpr hz0
  have hn0 : n ≠ 0 := by
    rintro rfl
    rw [map_zero] at h'
    exact mul_ne_zero hez (RatFunc.algebraMap_ne_zero hd0) h'
  refine .inr ?_
  rw [← Place.ord_tauCetiEquiv e, hP]
  have h1 := congrArg (adicOfIrreducible (irreducible_X_sub_C r)).ord h'
  rw [TauCeti.Place.ord_mul _ hez (RatFunc.algebraMap_ne_zero hd0),
    ord_adicOfIrreducible_algebraMap _ hd0, ord_adicOfIrreducible_algebraMap _ hn0,
    multiplicity_eq_zero_of_not_dvd (fun h ↦ hd (dvd_iff_isRoot.mp h))] at h1
  omega

/-- A function in the valuation ring of the place at infinity is regular at infinity. -/
theorem regInf_of_mem (e : T ≃ₐ[K] RatFunc K)
    (he : ∀ f : K[X], e (algebraMap K[X] T f) = algebraMap K[X] K⟮X⟯ f) {P : Place K T}
    (hP : Place.tauCetiEquiv e P = infty K) {z : T}
    (hz : z ∈ P.valuationSubring) : RegInf K z := by
  have hspec : e z * algebraMap K[X] K⟮X⟯ (e z).denom = algebraMap K[X] K⟮X⟯ (e z).num :=
    ((div_eq_iff (RatFunc.algebraMap_ne_zero (e z).denom_ne_zero)).mp
      (RatFunc.num_div_denom (e z))).symm
  refine ⟨(e z).num, (e z).denom, (e z).denom_ne_zero, ?_,
    e.injective (by rw [map_mul, he, he, hspec])⟩
  rcases eq_or_ne z 0 with rfl | hz0
  · simp
  have hord : 0 ≤ (Place.tauCetiEquiv e P).ord (e z) := by
    rw [Place.ord_tauCetiEquiv]
    exact hz.resolve_left hz0
  rw [hP, ord_infty, RatFunc.intDegree] at hord
  omega

/-- A function regular at infinity lies in the valuation ring of the place at infinity. -/
theorem mem_of_regInf (e : T ≃ₐ[K] RatFunc K)
    (he : ∀ f : K[X], e (algebraMap K[X] T f) = algebraMap K[X] K⟮X⟯ f) {P : Place K T}
    (hP : Place.tauCetiEquiv e P = infty K) {z : T}
    (hz : RegInf K z) : z ∈ P.valuationSubring := by
  obtain ⟨n, d, hd0, hle, h⟩ := hz
  rcases eq_or_ne z 0 with rfl | hz0
  · exact zero_mem _
  have h' : e z * algebraMap K[X] K⟮X⟯ d = algebraMap K[X] K⟮X⟯ n := by
    rw [← he, ← he, ← h, map_mul]
  have hez : e z ≠ 0 := (map_ne_zero e).mpr hz0
  refine .inr ?_
  rw [← Place.ord_tauCetiEquiv e, hP, ord_infty]
  have h1 := congrArg RatFunc.intDegree h'
  rw [RatFunc.intDegree_mul hez (RatFunc.algebraMap_ne_zero hd0), RatFunc.intDegree_polynomial,
    RatFunc.intDegree_polynomial] at h1
  omega

omit [Algebra K[X] T] in
/-- The coefficients of the minimal polynomial of a root of a monic polynomial over a valuation
ring lie in that ring. -/
theorem coeff_minpoly_mem (V : ValuationSubring T) {L : Type} [Field L] [Algebra T L] {x : L}
    {m : T[X]} (hm : m.Monic) (hx : aeval x m = 0) (hV : ∀ i, m.coeff i ∈ V) (i : ℕ) :
    (minpoly T x).coeff i ∈ V := by
  let : Algebra V L := ((algebraMap T L).comp V.subtype).toAlgebra
  have : IsScalarTower V T L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨m', hm', -, hm'm⟩ := lifts_and_degree_eq_and_monic
    ((lifts_iff_coeff_lifts (f := algebraMap V T) m).mpr fun i ↦ ⟨⟨_, hV i⟩, rfl⟩) hm
  have hint : IsIntegral V x := by
    refine ⟨m', hm'm, ?_⟩
    rw [IsScalarTower.algebraMap_eq V T L, ← eval₂_map, hm']
    exact hx
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' T hint, coeff_map]
  exact ((minpoly V x).coeff i).2

end Places

/-- **Finite specialization.** The statement of `exists_finite_specialization`, with regularity
at a place written out as integrality of the coefficients of the minimal polynomial. -/
theorem exists_specialization_places (k₀ K T₀ T : Type) [Field k₀] [Field K] [Field T₀]
    [Field T] [IsAlgClosed k₀] [IsAlgClosed K] [CharZero k₀]
    [Algebra k₀ K] [Algebra k₀ T₀] [Algebra K T] [Algebra T₀ T] [Algebra k₀ T]
    [IsScalarTower k₀ T₀ T] [IsScalarTower k₀ K T]
    (hT₀ : Nonempty (T₀ ≃ₐ[k₀] RatFunc k₀)) (hT : Nonempty (T ≃ₐ[K] RatFunc K))
    (hgen : IntermediateField.adjoin K (Set.range (algebraMap T₀ T)) = ⊤)
    (up : Place k₀ T₀ → Place K T)
    (hup : ∀ P x, (up P).ord (algebraMap T₀ T x) = P.ord x)
    (S₀ : Set (Place k₀ T₀))
    {ι L : Type} [Finite ι] [Field L] [Algebra T L] (b : Module.Basis ι T L)
    (A : Set L) (hA : A.Finite) :
    ∃ (L₀ : Type) (_ : Field L₀) (_ : Algebra T₀ L₀) (b₀ : Module.Basis ι T₀ L₀)
      (f : L → L₀), (∃ φ : Subring.closure A →+* L₀, ∀ z : Subring.closure A, f z = φ z) ∧
      (∀ i, f (b i) = b₀ i) ∧
      (∀ (σ : Equiv.Perm ι) x, x ∈ A → f (b.equiv b σ x) = b₀.equiv b₀ σ (f x)) ∧
      ∀ P₀ ∉ S₀, ∃ P ∉ up '' S₀, ∀ x ∈ A, (∀ i, (minpoly T x).coeff i ∈ P.valuationSubring) →
        ∀ i, (minpoly T₀ (f x)).coeff i ∈ P₀.valuationSubring := by
  classical
  obtain ⟨e₀, e, he⟩ := exists_algEquiv_ratFunc k₀ K T₀ T hT₀ hT hgen
  let : Algebra K[X] T := ((e.symm : K⟮X⟯ →+* T).comp (algebraMap K[X] K⟮X⟯)).toAlgebra
  let : Algebra k₀[X] T₀ := ((e₀.symm : k₀⟮X⟯ →+* T₀).comp (algebraMap k₀[X] k₀⟮X⟯)).toAlgebra
  have hae (f : K[X]) : e (algebraMap K[X] T f) = algebraMap K[X] K⟮X⟯ f := e.apply_symm_apply _
  have hae₀ (f : k₀[X]) : e₀ (algebraMap k₀[X] T₀ f) = algebraMap k₀[X] k₀⟮X⟯ f :=
    e₀.apply_symm_apply _
  have : IsFractionRing K[X] T := IsLocalization.isLocalization_of_algEquiv (nonZeroDivisors K[X])
    (AlgEquiv.ofRingEquiv (f := (e.symm : K⟮X⟯ ≃+* T)) fun _ ↦ rfl)
  have : IsFractionRing k₀[X] T₀ := IsLocalization.isLocalization_of_algEquiv
    (nonZeroDivisors k₀[X]) (AlgEquiv.ofRingEquiv (f := (e₀.symm : k₀⟮X⟯ ≃+* T₀)) fun _ ↦ rfl)
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k₀ K).injective
  have : CharZero T := charZero_of_injective_algebraMap (algebraMap K T).injective
  have : FiniteDimensional T L := b.finiteDimensional_of_finite
  -- an integral primitive element
  obtain ⟨θ, hθ⟩ := Field.exists_primitive_element T L
  let : Algebra K[X] L := ((algebraMap T L).comp (algebraMap K[X] T)).toAlgebra
  have : IsScalarTower K[X] T L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨s, hs0, hsint⟩ := ((IsFractionRing.isAlgebraic_iff K[X] T L).mpr
    (Algebra.IsAlgebraic.isAlgebraic (R := T) θ)).exists_integral_multiple
  let y : L := s • θ
  have hs0' : algebraMap K[X] T s ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective K[X] T)).mpr hs0
  have hytop : IntermediateField.adjoin T {y} = ⊤ := by
    refine eq_top_iff.mpr ?_
    rw [← hθ, IntermediateField.adjoin_simple_le_iff]
    have h1 : θ = algebraMap T L (algebraMap K[X] T s)⁻¹ * y := by
      rw [show y = algebraMap T L (algebraMap K[X] T s) * θ from Algebra.smul_def s θ,
        ← mul_assoc, ← map_mul, inv_mul_cancel₀ hs0', map_one, one_mul]
    rw [h1]
    exact mul_mem (IntermediateField.algebraMap_mem _ _)
      (IntermediateField.mem_adjoin_simple_self T y)
  have hyT : IsIntegral T y := Algebra.IsIntegral.isIntegral y
  let p := minpoly K[X] y
  have hpm : p.Monic := minpoly.monic hsint
  have hpy : minpoly T y = p.map (algebraMap K[X] T) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' T hsint
  have hpi : Irreducible p := minpoly.irreducible hsint
  -- the finitely many functions to keep
  have hbg (i : ι) : ∃ g : T[X], aeval y g = b i := by
    have h1 : b i ∈ IntermediateField.adjoin T {y} := hytop ▸ IntermediateField.mem_top
    have h2 := (IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hyT.isAlgebraic).le h1
    exact (Algebra.adjoin_singleton_eq_range_aeval T y ▸ h2 : b i ∈ (aeval y).range)
  choose g hg using hbg
  let E : Set T := (⋃ i, ((g i).coeffs : Set T)) ∪
    (⋃ j ∈ Finset.range p.natDegree, Set.range (b.repr (y ^ j))) ∪
    (⋃ x ∈ A, Set.range (b.repr x) ∪ ((minpoly T x).coeffs : Set T)) ∪ {0}
  have hE : E.Finite :=
    (((Set.finite_iUnion fun i ↦ Finset.finite_toSet _).union
      ((Finset.finite_toSet _).biUnion fun j _ ↦ Set.finite_range _)).union
      (hA.biUnion fun x _ ↦ (Set.finite_range _).union (Finset.finite_toSet _))).union
      (Set.finite_singleton 0)
  have hEmin (x : L) (hx : x ∈ A) (i : ℕ) : (minpoly T x).coeff i ∈ E := by
    by_cases hi : (minpoly T x).coeff i = 0
    · exact .inr hi
    · exact .inl (.inr (Set.mem_biUnion hx (.inr (coeff_mem_coeffs hi))))
  obtain ⟨B, _, u, v, hu, hEu, ⟨q, hqm, hqu, hqv⟩, hfin, hinf⟩ :=
    exists_specialization_ring (k₀ := k₀) (T₀ := T₀) E hE hpm hpi
  have hqd : q.natDegree = p.natDegree := by
    rw [← natDegree_map_eq_of_injective hu, hqu, hpm.natDegree_map]
  obtain ⟨L₀, _, _, b₀, f, hφ, hb₀, hperm, heq⟩ :=
    exists_specialization_field u hu v hqm hqv (hpy.trans hqu.symm) hyT hytop b
      (fun i ↦ by
        obtain ⟨g', hg'⟩ := (mem_lifts _).mp ((lifts_iff_coeffs_subset_range (f := u) (g i)).mpr
          fun x hx ↦ hEu (.inl (.inl (.inl (Set.mem_iUnion_of_mem i hx)))))
        exact ⟨g', by rw [hg', hg]⟩)
      (fun j hj i ↦ hEu (.inl (.inl (.inr (Set.mem_biUnion
        (Finset.mem_coe.mpr (Finset.mem_range.mpr (hqd ▸ hj))) ⟨i, rfl⟩)))))
      A (fun x hx i ↦ hEu (.inl (.inr (Set.mem_biUnion hx (.inl ⟨i, rfl⟩)))))
  refine ⟨L₀, inferInstance, inferInstance, b₀, f, hφ, hb₀, hperm, fun P₀ hP₀ ↦ ?_⟩
  -- it suffices to compare the tracked functions at `P` and `P₀`
  suffices h : ∃ P ∉ up '' S₀, ∀ w : B, u w ∈ E → u w ∈ P.valuationSubring →
      v w ∈ P₀.valuationSubring by
    obtain ⟨P, hP, h⟩ := h
    refine ⟨P, hP, fun x hx hreg ↦ ?_⟩
    obtain ⟨m, hm⟩ := (mem_lifts _).mp ((lifts_iff_coeff_lifts (f := u) (minpoly T x)).mpr
      fun i ↦ hEu (hEmin x hx i))
    have hmm : m.Monic := monic_of_injective hu
      (hm ▸ minpoly.monic (Algebra.IsIntegral.isIntegral x))
    refine coeff_minpoly_mem _ (hmm.map v) (heq x hx m (hm ▸ minpoly.aeval T x)) fun i ↦ ?_
    have hc : u (m.coeff i) = (minpoly T x).coeff i := by rw [← hm, coeff_map]
    rw [coeff_map]
    exact h _ (hc ▸ hEmin x hx i) (hc ▸ hreg i)
  have hup' (P₁ : Place k₀ T₀) (f : k₀[X]) :
      (Place.tauCetiEquiv e (up P₁)).ord (algebraMap K[X] K⟮X⟯ (f.map (algebraMap k₀ K))) =
        (Place.tauCetiEquiv e₀ P₁).ord (algebraMap k₀[X] k₀⟮X⟯ f) := by
    rw [← algebraMap_ratFunc_algebraMap, ← hae₀, ← he, Place.ord_tauCetiEquiv, hup,
      Place.ord_tauCetiEquiv]
  rcases eq_infty_or_exists_eq_adicOfIrreducible_X_sub_C_of_isAlgClosed
    (Place.tauCetiEquiv e₀ P₀) with hP | ⟨a, hP⟩
  · -- the place at infinity
    refine ⟨up P₀, ?_, fun w hw hreg ↦ mem_of_regInf e₀ hae₀ hP
      (hinf w hw (regInf_of_mem e hae (eq_infty_of_ord_X_neg ?_) hreg))⟩
    · rintro ⟨P₁, hP₁, h⟩
      refine hP₀ ((Place.ext (funext fun x ↦ ?_) : P₁ = P₀) ▸ hP₁)
      rw [← hup, h, hup]
    · have h := hup' P₀ X
      rw [Polynomial.map_X, RatFunc.algebraMap_X, RatFunc.algebraMap_X, hP, ord_infty,
        RatFunc.intDegree_X] at h
      rw [h]
      norm_num
  · -- the point `a`
    obtain ⟨r, hr, hreg⟩ := hfin a
    have hP' : Place.tauCetiEquiv e ((Place.tauCetiEquiv e).symm
        (adicOfIrreducible (irreducible_X_sub_C r))) =
          adicOfIrreducible (irreducible_X_sub_C r) := Equiv.apply_symm_apply _ _
    refine ⟨(Place.tauCetiEquiv e).symm (adicOfIrreducible (irreducible_X_sub_C r)), ?_,
      fun w hw hw' ↦ mem_of_regFin e₀ hae₀ hP (hreg w hw (regFin_of_mem e hae hP' hw'))⟩
    rintro ⟨P₁, hP₁, h⟩
    rw [Equiv.eq_symm_apply] at h
    rcases eq_infty_or_exists_eq_adicOfIrreducible_X_sub_C_of_isAlgClosed
      (Place.tauCetiEquiv e₀ P₁) with h1 | ⟨c, h1⟩
    · have h2 := hup' P₁ X
      rw [h, h1, Polynomial.map_X, ord_adicOfIrreducible_algebraMap _ X_ne_zero, ord_infty,
        RatFunc.algebraMap_X, RatFunc.intDegree_X] at h2
      omega
    · have h2 := hup' P₁ (X - C c)
      rw [h, h1, ord_adicOfIrreducible_algebraMap_irreducible _ (irreducible_X_sub_C c),
        ite_eq_left (Associated.refl _), Polynomial.map_sub, Polynomial.map_X,
        Polynomial.map_C] at h2
      have h3 := eq_adicOfIrreducible_X_sub_C_of_ord_pos _ (h2.symm ▸ one_pos)
      have h4 := (adicOfIrreducible_eq_adicOfIrreducible_iff _ _).mp h3
      have h5 : r = algebraMap k₀ K c := by
        have := eq_of_monic_of_associated (monic_X_sub_C _) (monic_X_sub_C _) h4
        exact C_injective (sub_right_injective this)
      have h6 : c = a := hr c h5.symm
      subst h6
      exact hP₀ ((Place.tauCetiEquiv e₀).injective (h1.trans hP.symm) ▸ hP₁)

end SectionConjecture.Standard.LineDescent
