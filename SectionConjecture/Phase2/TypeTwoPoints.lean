import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.NumberTheory.Padics.PadicNumbers
import SectionConjecture.Foundations.RankOneValuation
import SectionConjecture.Valuation.Chevalley

/-!
# Gauss valuations on an algebraic closure of a function field

Let `C` be an algebraically closed field with a valuation ring `O`, and let `z` be
transcendental over `C`. The Gauss valuation of `C(z)`, for which `z` is integral with residue
transcendental over the residue field of `O`, prolongs to every extension `L` of `C(z)`. If `O`
has rank one and `L` is algebraic over `C(z)`, the prolongation has rank one. These are the
points of type two of the analytic curves in §4 of *The p-adic section conjecture* (6 October
2026).

We also record that the nonzero algebraic numbers over `ℚ_p` have values which are rational
powers of the value of `p`.
-/

namespace SectionConjecture.Phase2

open scoped Polynomial

section Gauss

variable {C L : Type*} [Field C] [Field L] [Algebra C L]

/-- The Gauss valuation with parameter `z` prolongs to every extension of `C(z)`. -/
theorem exists_gauss_prolongation (O : ValuationSubring C) {z : L} (hz : Transcendental C z) :
    ∃ V : ValuationSubring L, (∀ c : C, algebraMap C L c ∈ V ↔ c ∈ O) ∧ z ∈ V ∧
      ∀ c : C, z - algebraMap C L c ∉ V.nonunits := by
  let κ := IsLocalRing.ResidueField O
  let M := AlgebraicClosure (FractionRing κ[X])
  let ev : O[X] →+* L := Polynomial.eval₂RingHom ((algebraMap C L).comp O.subtype) z
  have hev (f : O[X]) : ev f = Polynomial.aeval z (f.map O.subtype) := by
    simp [ev, Polynomial.aeval_def, Polynomial.eval₂_map]
  have hinj : Function.Injective ev := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    rw [hev] at hf
    have := (transcendental_iff.mp hz) _ hf
    exact (Polynomial.map_eq_zero_iff Subtype.val_injective).mp this
  let e : O[X] ≃+* ev.range := RingEquiv.ofBijective ev.rangeRestrict
    ⟨fun a b h ↦ hinj (congrArg Subtype.val h), ev.rangeRestrict_surjective⟩
  let g : κ[X] →+* M := algebraMap κ[X] M
  have hg : Function.Injective g := by
    have : g = (algebraMap (FractionRing κ[X]) M).comp (algebraMap κ[X] (FractionRing κ[X])) :=
      IsScalarTower.algebraMap_eq _ _ _
    rw [this]
    exact (algebraMap (FractionRing κ[X]) M).injective.comp (IsFractionRing.injective _ _)
  let φ : ev.range →+* M :=
    (g.comp (Polynomial.mapRingHom (IsLocalRing.residue O))).comp e.symm.toRingHom
  obtain ⟨V, hV, ψ, hψ, hu⟩ := ValuationSubring.exists_extend ev.range φ
  have hφ (f : O[X]) (h : ev f ∈ V) : ψ ⟨ev f, h⟩ = g (f.map (IsLocalRing.residue O)) := by
    have h1 := hψ ⟨ev f, f, rfl⟩
    have h2 : e.symm ⟨ev f, f, rfl⟩ = f := by
      rw [RingEquiv.symm_apply_eq]
      rfl
    rw [h1]
    change g ((e.symm ⟨ev f, f, rfl⟩).map _) = _
    rw [h2]
  have hC (c : O) : ev (Polynomial.C c) = algebraMap C L c := by simp [ev]
  have hX : ev Polynomial.X = z := by simp [ev]
  have hmem (f : O[X]) : ev f ∈ V := hV ⟨f, rfl⟩
  have hconst (c : C) : algebraMap C L c ∈ V ↔ c ∈ O := by
    refine ⟨fun h ↦ ?_, fun h ↦ hC ⟨c, h⟩ ▸ hmem _⟩
    by_contra hc
    have hi : c⁻¹ ∈ O := (O.mem_or_inv_mem c).resolve_left hc
    have hc0 : c ≠ 0 := by rintro rfl; exact hc O.zero_mem
    have hr : IsLocalRing.residue O ⟨c⁻¹, hi⟩ = 0 := by
      rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hun
      obtain ⟨d, hd⟩ := hun.exists_right_inv
      have hd' : c⁻¹ * (d : C) = 1 := congrArg Subtype.val hd
      exact hc (by rw [← inv_inv c, inv_eq_of_mul_eq_one_right hd']; exact d.2)
    have h1 := hφ (Polynomial.C ⟨c⁻¹, hi⟩) (hmem _)
    rw [Polynomial.map_C, hr, map_zero, map_zero] at h1
    have h2 : (⟨ev (Polynomial.C ⟨c⁻¹, hi⟩), hmem _⟩ : V) * ⟨algebraMap C L c, h⟩ = 1 := by
      apply Subtype.ext
      change ev _ * algebraMap C L c = 1
      rw [hC, ← map_mul, inv_mul_cancel₀ hc0, map_one]
    have h3 := congrArg ψ h2
    rw [map_mul, h1, zero_mul, map_one] at h3
    exact zero_ne_one h3
  have hzV : z ∈ V := hX ▸ hmem _
  refine ⟨V, hconst, hzV, fun c hc ↦ ?_⟩
  by_cases hcO : c ∈ O
  · have h1 : ev (Polynomial.X - Polynomial.C ⟨c, hcO⟩) = z - algebraMap C L c := by
      rw [map_sub, hX, hC]
    have h2 := hφ (Polynomial.X - Polynomial.C ⟨c, hcO⟩) (hmem _)
    have h3 : ψ ⟨_, hmem (Polynomial.X - Polynomial.C ⟨c, hcO⟩)⟩ ≠ 0 := by
      rw [h2, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      exact (map_ne_zero_iff g hg).mpr (Polynomial.X_sub_C_ne_zero _)
    have h4 := (V.valuation_eq_one_iff _).mp (hu _ h3)
    change V.valuation (ev (Polynomial.X - Polynomial.C ⟨c, hcO⟩)) = 1 at h4
    rw [h1] at h4
    exact absurd h4 (ne_of_lt hc)
  · apply hcO
    rw [← hconst]
    have h1 := V.sub_mem hzV (V.nonunits_subset hc)
    rwa [sub_sub_cancel] at h1

variable [IsAlgClosed C]

/-- For a Gauss valuation each nonzero polynomial in `z` has the value of a constant. -/
theorem exists_constant_value {V : ValuationSubring L} {z : L} (hz : z ∈ V)
    (hzc : ∀ c : C, z - algebraMap C L c ∉ V.nonunits) (f : C[X]) (hf : f ≠ 0) :
    ∃ c : C, c ≠ 0 ∧ V.valuation (Polynomial.aeval z f) = V.valuation (algebraMap C L c) := by
  have hroot (a : C) : ∃ c : C, c ≠ 0 ∧
      V.valuation (z - algebraMap C L a) = V.valuation (algebraMap C L c) := by
    by_cases ha : algebraMap C L a ∈ V
    · exact ⟨1, one_ne_zero, by
        rw [map_one, map_one]
        exact le_antisymm ((V.valuation_le_one_iff _).mpr (V.sub_mem hz ha))
          (not_lt.mp (hzc a))⟩
    · refine ⟨a, by rintro rfl; exact ha (by rw [map_zero]; exact V.zero_mem), ?_⟩
      have h1 : 1 < V.valuation (algebraMap C L a) := by
        rw [← not_le, V.valuation_le_one_iff]
        exact ha
      exact Valuation.map_sub_eq_of_lt_right _
        (((V.valuation_le_one_iff _).mpr hz).trans_lt h1)
  have hprod (s : Multiset C) : ∃ c : C, c ≠ 0 ∧
      V.valuation (Polynomial.aeval z (s.map fun a ↦ Polynomial.X - Polynomial.C a).prod) =
        V.valuation (algebraMap C L c) := by
    induction s using Multiset.induction_on with
    | empty => exact ⟨1, one_ne_zero, by simp⟩
    | cons a s ih =>
      obtain ⟨c, hc, h⟩ := ih
      obtain ⟨d, hd, h'⟩ := hroot a
      refine ⟨d * c, mul_ne_zero hd hc, ?_⟩
      rw [Multiset.map_cons, Multiset.prod_cons, map_mul, map_mul, h, map_mul, map_mul, ← h']
      simp
  obtain ⟨c, hc, h⟩ := hprod f.roots
  refine ⟨f.leadingCoeff * c, mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hf) hc, ?_⟩
  conv_lhs => rw [(IsAlgClosed.splits f).eq_prod_roots]
  rw [map_mul, map_mul, h, Polynomial.aeval_C, map_mul, map_mul]

/-- A prolongation of a Gauss valuation to an algebraic extension has rank one when the
valuation of the constants has rank one. -/
theorem isCoatom_of_gauss {W V : ValuationSubring L} (hW : IsCoatom W) {π : C}
    (hπ : (algebraMap C L π)⁻¹ ∉ W) (hVW : ∀ c : C, algebraMap C L c ∈ V ↔ algebraMap C L c ∈ W)
    {z : L} (hz : z ∈ V) (hzc : ∀ c : C, z - algebraMap C L c ∉ V.nonunits)
    (halg : Algebra.IsAlgebraic (Algebra.adjoin C {z}) L) : IsCoatom V := by
  refine isCoatom_of_valuation_pow_eq hW hπ hVW fun y hy ↦ ?_
  obtain ⟨q, hq, hqy⟩ := halg.isAlgebraic y
  have hinj : Function.Injective (algebraMap (Algebra.adjoin C {z}) L) := Subtype.val_injective
  obtain ⟨i, j, hij, hi, hj, hv⟩ := exists_valuation_coeff_eq_mul_pow V.valuation
    (q := q.map (algebraMap (Algebra.adjoin C {z}) L))
    ((Polynomial.map_ne_zero_iff hinj).mpr hq) hy (by rwa [Polynomial.eval_map_algebraMap])
  have hcoef (m : ℕ) (hm : (q.map (algebraMap (Algebra.adjoin C {z}) L)).coeff m ≠ 0) :
      ∃ c : C, c ≠ 0 ∧ V.valuation ((q.map (algebraMap (Algebra.adjoin C {z}) L)).coeff m) =
        V.valuation (algebraMap C L c) := by
    rw [Polynomial.coeff_map] at hm ⊢
    obtain ⟨f, hf⟩ := (Algebra.adjoin_singleton_eq_range_aeval C z ▸ (q.coeff m).2 :
      ((q.coeff m : L)) ∈ (Polynomial.aeval z : C[X] →ₐ[C] L).range)
    have hf' : Polynomial.aeval z f = algebraMap (Algebra.adjoin C {z}) L (q.coeff m) := hf
    rw [← hf'] at hm ⊢
    exact exists_constant_value hz hzc f (by rintro rfl; simp at hm)
  obtain ⟨c, hc, hci⟩ := hcoef i hi
  obtain ⟨d, hd, hdj⟩ := hcoef j hj
  refine ⟨j - i, Nat.sub_pos_of_lt hij, c / d, div_ne_zero hc hd, ?_⟩
  have hd0 : V.valuation (algebraMap C L d) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr ((_root_.map_ne_zero _).mpr hd)
  rw [hci, hdj] at hv
  rw [map_pow, map_div₀, map_div₀, hv, mul_div_cancel_left₀ _ hd0]

end Gauss

/-- The value of an algebraic number over `ℚ_p` is a rational power of the value of `p`. -/
theorem exists_valuation_pow_eq_padic {p : ℕ} [Fact p.Prime] {C : Type*} [Field C]
    [Algebra ℚ_[p] C] [Algebra.IsAlgebraic ℚ_[p] C] (O : ValuationSubring C)
    (hO : ∀ a : ℚ_[p], ‖a‖ ≤ 1 → algebraMap ℚ_[p] C a ∈ O) {c : C} (hc : c ≠ 0) :
    ∃ m : ℕ, 0 < m ∧ ∃ i : ℤ, O.valuation c ^ m = O.valuation (p : C) ^ i := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpC : O.valuation (p : C) ≠ 0 := by
    rw [Valuation.ne_zero_iff, ← map_natCast (algebraMap ℚ_[p] C)]
    exact (_root_.map_ne_zero _).mpr hp0
  have hunit (a : ℚ_[p]) (ha : ‖a‖ = 1) : O.valuation (algebraMap ℚ_[p] C a) = 1 := by
    have ha0 : a ≠ 0 := by rintro rfl; simp at ha
    refine le_antisymm ((O.valuation_le_one_iff _).mpr (hO a ha.le)) ?_
    have h := (O.valuation_le_one_iff _).mpr (hO a⁻¹ (by rw [norm_inv, ha, inv_one]))
    rw [map_inv₀, map_inv₀] at h
    exact (inv_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr
      ((_root_.map_ne_zero _).mpr ha0)))).mp h
  have hval (a : ℚ_[p]) (ha : a ≠ 0) :
      O.valuation (algebraMap ℚ_[p] C a) = O.valuation (p : C) ^ a.valuation := by
    have h := hunit (a / (p : ℚ_[p]) ^ a.valuation) (by
      rw [norm_div, norm_zpow, Padic.norm_p, Padic.norm_eq_zpow_neg_valuation ha, inv_zpow',
        div_self (zpow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero))])
    rw [map_div₀, map_zpow₀, map_natCast, map_div₀, map_zpow₀] at h
    exact (div_eq_one_iff_eq (zpow_ne_zero _ hpC)).mp h
  obtain ⟨q, hq, hqc⟩ := Algebra.IsAlgebraic.isAlgebraic (R := ℚ_[p]) c
  obtain ⟨i, j, hij, hi, hj, hv⟩ := exists_valuation_coeff_eq_mul_pow O.valuation
    (q := q.map (algebraMap ℚ_[p] C)) ((Polynomial.map_ne_zero_iff
      (algebraMap ℚ_[p] C).injective).mpr hq) hc (by rwa [Polynomial.eval_map_algebraMap])
  rw [Polynomial.coeff_map] at hi hj
  simp only [Polynomial.coeff_map] at hv
  rw [hval _ ((_root_.map_ne_zero _).mp hi), hval _ ((_root_.map_ne_zero _).mp hj)] at hv
  refine ⟨j - i, Nat.sub_pos_of_lt hij, (q.coeff i).valuation - (q.coeff j).valuation, ?_⟩
  rw [zpow_sub₀ hpC, hv, mul_div_cancel_left₀ _ (zpow_ne_zero _ hpC)]

end SectionConjecture.Phase2
