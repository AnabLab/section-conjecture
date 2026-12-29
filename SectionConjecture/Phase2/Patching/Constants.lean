import SectionConjecture.Phase2.Patching.Near
import Mathlib.NumberTheory.Padics.Complex

/-!
# The completed algebraic constants

An algebraic closure of `ℚ_p` with a valuation ring `V` above `ℤ_p` embeds in `ℂ_p` with dense
image, and `V` is the ring of elements of absolute value at most one. For the gluing step of §3
(`prop:patching`) of *The p-adic section conjecture* (6 October 2026), which takes place over the
completed algebraic closure.
-/

namespace SectionConjecture.Phase2

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra ℚ_[p] K]

/-- The absolute value of `ℂ_p` induces the given valuation ring. -/
theorem norm_le_one_iff_mem (V : ValuationSubring K) (hV : ∀ a : ℚ_[p], ‖a‖ ≤ 1 →
    algebraMap ℚ_[p] K a ∈ V) (hp : (p : K)⁻¹ ∉ V) (κ : K →ₐ[ℚ_[p]] PadicAlgCl p) (x : K) :
    ‖κ x‖ ≤ 1 ↔ x ∈ V := by
  have key {x : K} (hx : ‖κ x‖ ≤ 1) : x ∈ V := by
    have hint : IsIntegral ℚ_[p] x :=
      (isIntegral_algHom_iff κ κ.injective).mp (Algebra.IsIntegral.isIntegral (κ x))
    have h1 : spectralValue (minpoly ℚ_[p] (κ x)) ≤ 1 := hx
    rw [minpoly.algHom_eq κ κ.injective, spectralValue_le_one_iff (minpoly.monic hint)] at h1
    rw [← V.valuation_le_one_iff]
    refine valuation_le_of_monic V.valuation le_rfl (d := (minpoly ℚ_[p] x).natDegree)
      (fun i ↦ -algebraMap ℚ_[p] K ((minpoly ℚ_[p] x).coeff i)) (fun i ↦ ?_) ?_
    · rw [Valuation.map_neg, V.valuation_le_one_iff]
      exact hV _ (h1 i)
    · have h2 := minpoly.aeval ℚ_[p] x
      rw [(minpoly.monic hint).as_sum] at h2
      simp only [map_add, map_pow, Polynomial.aeval_X, map_sum, map_mul, Polynomial.aeval_C] at h2
      rw [eq_neg_of_add_eq_zero_left h2, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ (neg_mul _ _).symm
  refine ⟨key, fun hx ↦ ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hκp : ‖κ (p : K)‖ = (p : ℝ)⁻¹ := by
    rw [map_natCast, ← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), PadicAlgCl.norm_extends,
      Padic.norm_p]
  have hp1 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (p : ℝ) hlt
  have h1 : (p : K)⁻¹ * (x ^ n)⁻¹ ∈ V := by
    refine key ?_
    rw [map_mul, map_inv₀, map_inv₀, map_pow, norm_mul, norm_inv, norm_inv, norm_pow, hκp, inv_inv]
    exact mul_inv_le_one_of_le₀ hn.le (hp1.le.trans hn.le)
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [map_zero, norm_zero] at hlt
    exact absurd hlt (by norm_num)
  refine hp ?_
  have h2 := V.mul_mem _ _ h1 (V.toSubring.pow_mem hx n)
  rwa [mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hx0), mul_one] at h2

/-- An algebraic closure of `ℚ_p` with a valuation ring above `ℤ_p` embeds densely in `ℂ_p`,
identifying that valuation ring with the closed unit ball. -/
theorem exists_constants_embedding [IsAlgClosed K] [Algebra.IsAlgebraic ℚ_[p] K]
    (V : ValuationSubring K) (hV : ∀ a : ℚ_[p], ‖a‖ ≤ 1 → algebraMap ℚ_[p] K a ∈ V)
    (hp : (p : K)⁻¹ ∉ V) :
    ∃ κ : K →+* ℂ_[p], DenseRange κ ∧ (∀ x, ‖κ x‖ ≤ 1 ↔ x ∈ V) ∧ ‖κ p‖ = 1 / (p : ℝ) := by
  have : IsAlgClosure ℚ_[p] K := ⟨inferInstance, inferInstance⟩
  let e : K ≃ₐ[ℚ_[p]] PadicAlgCl p := IsAlgClosure.equiv ℚ_[p] K (PadicAlgCl p)
  refine ⟨(algebraMap (PadicAlgCl p) ℂ_[p]).comp e.toAlgHom.toRingHom, ?_, fun x ↦ ?_, ?_⟩
  · have h1 : DenseRange (algebraMap (PadicAlgCl p) ℂ_[p]) :=
      UniformSpace.Completion.denseRange_coe
    exact h1.comp e.surjective.denseRange
      (AddMonoidHomClass.isometry_of_norm _ (PadicComplex.norm_extends p)).continuous
  · rw [← norm_le_one_iff_mem V hV hp e.toAlgHom x]
    exact iff_of_eq (congrArg (· ≤ (1 : ℝ)) (PadicComplex.norm_extends p (e x)))
  · rw [map_natCast, ← map_natCast (algebraMap ℚ_[p] ℂ_[p])]
    exact (PadicComplex.norm_extends' p (p : ℚ_[p])).trans (by rw [Padic.norm_p, one_div])

end SectionConjecture.Phase2
