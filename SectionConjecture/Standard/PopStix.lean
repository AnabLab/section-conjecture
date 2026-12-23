import SectionConjecture.PartI.PointSectionSurj
import SectionConjecture.Standard.ProjectiveFixedPoint
import SectionConjecture.Standard.ProjectiveValuation
import SectionConjecture.Standard.SegreMax

/-!
# Valuative localization of sections over p-adic fields

For a smooth proper hyperbolic curve, a section fixes a valuation of the maximal
unramified extension above the p-adic valuation. We represent this valuation by any
prolongation to the algebraic closure. Only its restriction to the fixed field of
the inertia kernel is required to be invariant.
-/

namespace SectionConjecture.Standard

/-- Enlarge a finite set of nonzero elements of the maximal unramified
extension to a Galois-stable finite set (Pop–Stix §5.1.2). -/
private theorem exists_finite_stable_coordinates {k F : Type} [Field k] [Field F]
    [Algebra k F] [CharZero F] (X : Finset (Ω F)) :
    ∃ S : Finset (Ω F), 0 ∉ S ∧
      (∀ x ∈ X, x ≠ 0 → x ∈ IntermediateField.fixedField (inertiaKernel k F) → x ∈ S) ∧
      (∀ x ∈ S, x ∈ IntermediateField.fixedField (inertiaKernel k F)) ∧
      ∀ (σ : Gal(Ω F / F)) x, σ x ∈ S ↔ x ∈ S := by
  classical
  let L := IntermediateField.fixedField (inertiaKernel k F)
  let Y := X.filter fun x ↦ x ≠ 0 ∧ x ∈ L
  let U := ⋃ x ∈ (Y : Set (Ω F)), Set.range fun σ : Gal(Ω F / F) ↦ σ x
  have hf : U.Finite := Y.finite_toSet.biUnion fun x _ ↦ (isLocallyConstant_apply x).range_finite
  have hm (x : Ω F) : x ∈ hf.toFinset ↔ ∃ y ∈ Y, ∃ σ : Gal(Ω F / F), σ y = x := by
    simp only [Set.Finite.mem_toFinset, U, Set.mem_iUnion, Finset.mem_coe, Set.mem_range,
      exists_prop]
  refine ⟨hf.toFinset, ?_, ?_, ?_, ?_⟩
  · intro h
    obtain ⟨y, hy, σ, hσ⟩ := (hm _).mp h
    exact (Finset.mem_filter.mp hy).2.1 ((map_eq_zero_iff σ σ.injective).mp hσ)
  · intro x hx hx0 hxL
    exact (hm _).mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hx0, hxL⟩, 1, rfl⟩
  · intro x hx
    obtain ⟨y, hy, σ, rfl⟩ := (hm _).mp hx
    refine (IntermediateField.mem_fixedField_iff _ _).mpr fun τ hτ ↦ ?_
    have hN : (inertiaKernel k F).Normal := inferInstance
    have hc : σ⁻¹ * τ * σ ∈ inertiaKernel k F := by
      simpa only [inv_inv] using hN.conj_mem τ hτ σ⁻¹
    have he := (IntermediateField.mem_fixedField_iff _ _).mp
      (show y ∈ L from (Finset.mem_filter.mp hy).2.2) _ hc
    change σ.symm (τ (σ y)) = y at he
    exact σ.symm_apply_eq.mp he
  · intro σ x
    rw [hm, hm]
    constructor
    · rintro ⟨y, hy, τ, he⟩
      exact ⟨y, hy, σ⁻¹ * τ, show σ.symm (τ y) = x by rw [he, AlgEquiv.symm_apply_apply]⟩
    · rintro ⟨y, hy, τ, rfl⟩
      exact ⟨y, hy, σ * τ, rfl⟩

/-- **Standard result.** Pop and Stix, *Arithmetic in the fundamental group of a
p-adic curve: On the p-adic section conjecture for curves*, arXiv:1111.1354v1,
Theorem 26 (p. 18), proper case. In the function field presentation, the valuation
contains the p-adic integers and has `p` in its maximal ideal. Section 5.1.2
identifies the fixed-point condition with containment in a decomposition group.

Searched Mathlib, openai/math and the other pinned Lean dependencies for Pop–Stix,
valuative localization and the p-adic section conjecture. The openai/math preprint
cites this theorem in Section 7 but does not formalize it. -/
theorem pop_stix_localization (p : ℕ) [Fact p.Prime] (k : Type) [Field k]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] (F : Type) [Field F] [Algebra k F]
    (hF : IsCurveFunctionField k F) (hg : 2 ≤ genus k F) (s : GaloisSection k F) :
    ∃ W : ValuationSubring (Ω F),
      (∀ a : ℚ_[p], ‖a‖ ≤ 1 → algebraMap k (Ω F) (algebraMap ℚ_[p] k a) ∈ W) ∧
      (p : Ω F)⁻¹ ∉ W ∧
      ∀ (g : GK k F) (σ : Gal(Ω F / F)), (σ : Pi1 k F) = s.toHom g →
        ∀ x ∈ IntermediateField.fixedField (inertiaKernel k F), σ x ∈ W ↔ x ∈ W := by
  classical
  let : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  let A := {x : Ω F | ∃ a : ℚ_[p], ‖a‖ ≤ 1 ∧ x = algebraMap k (Ω F) (algebraMap ℚ_[p] k a)}
  let B : Set (Ω F) := {(p : Ω F)⁻¹}
  let L := IntermediateField.fixedField (inertiaKernel k F)
  let R : Set (Ω F × Ω F) := {z | z.1 ∈ L ∧
    ∃ (g : GK k F) (σ : Gal(Ω F / F)), (σ : Pi1 k F) = s.toHom g ∧ σ z.1 = z.2}
  suffices ∃ W : ValuationSubring (Ω F), (∀ a ∈ A, a ∈ W) ∧ (∀ b ∈ B, b ∉ W) ∧
      ∀ x y, (x, y) ∈ R → (y ∈ W ↔ x ∈ W) by
    obtain ⟨W, hA, hB, h⟩ := this
    exact ⟨W, fun a ha ↦ hA _ ⟨a, ha, rfl⟩, hB _ rfl, fun g σ hσ x hx ↦
      h _ _ ⟨hx, g, σ, hσ, rfl⟩⟩
  apply exists_valuationSubring_of_finite_membership_constraints
  intro X
  obtain ⟨S, h0, hX, hS, hgal⟩ := exists_finite_stable_coordinates (k := k) X
  let D := segreProducts S
  have het (d : Ω F) (hd : d ∈ D) : d ∈ L := by
    obtain ⟨T, hT, rfl⟩ := mem_segreProducts_iff.mp hd
    exact prod_mem fun x hx ↦ hS x (hT hx)
  have heq (σ : Gal(Ω F / F)) (d : Ω F) : σ d ∈ D ↔ d ∈ D :=
    map_mem_segreProducts_iff σ.toRingEquiv (hgal σ) d
  have hd0 : 0 ∉ D := zero_notMem_segreProducts h0
  obtain ⟨T, ht, htd, I, hprime, hpI, hvan, hinv⟩ :=
    pop_stix_projective_fixed_point p k F hF hg s D (segreProducts_nonempty S) hd0 het heq
  have hp : (p : Ω F) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  obtain ⟨W, ha, hb, hm⟩ := exists_valuationSubring_of_projective_chart A (p : Ω F) D T hp ht
    htd hd0 I hprime.ne_top hpI (fun d hd hn t hT ↦ (hvan d hd t hT).mpr hn)
  have hh (x : Ω F) : IsMaxSegreProduct W S x ↔ x ∈ T := by
    exact ⟨fun h ↦ (hm x h.1).mpr h.2, fun h ↦ ⟨htd h, (hm x (htd h)).mp h⟩⟩
  refine ⟨W, ha, ?_, ?_⟩
  · rintro b (rfl : b = (p : Ω F)⁻¹)
    exact hb
  · rintro x hx y ⟨hxL, g, σ, hσ, he⟩
    change σ x = y at he
    subst y
    by_cases hz : x = 0
    · simp [hz]
    exact mem_valuationSubring_iff_of_preserves_max_segreProduct S h0 σ.toRingEquiv (hgal σ)
      W (fun d ↦ (hh (σ d)).trans (((hinv g σ hσ).1 d).trans (hh d).symm)) x (hX x hx hz hxL)

end SectionConjecture.Standard
