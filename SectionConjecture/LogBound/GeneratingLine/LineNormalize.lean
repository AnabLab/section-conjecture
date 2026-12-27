import Mathlib.FieldTheory.Separable
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-! Spreading the monic polynomial of the moving punctures. -/

set_option autoImplicit false

noncomputable section
open Polynomial

namespace SectionConjecture.LogBound.SeedEstimates.GeneratingLine

variable {R : Type} [CommRing R]

/-- One extra degree in the second slot keeps the Bézout identity valid
when the input polynomial is constant. -/
private def paddedRes (p : R[X]) :=
  p.resultant p.derivative p.natDegree (p.natDegree - 1 + 1)

private lemma paddedRes_ne_zero (π : R →+* ℂ) (p : R[X])
    (hd : (p.map π).natDegree = p.natDegree) (hn : p.map π ≠ 0)
    (hs : (p.map π).Separable) : π (paddedRes p) ≠ 0 := by
  unfold paddedRes
  rw [← resultant_map_map, ← derivative_map, ← hd, ← natDegree_derivative,
    resultant_add_right_deg _ _ _ _ _ le_rfl, pow_one, coeff_natDegree]
  exact mul_ne_zero (leadingCoeff_ne_zero.mpr hn) (resultant_ne_zero _ _ hs)

private lemma separable_map_of_paddedRes {S : Type} [CommRing S] (φ : R →+* S)
    (p : R[X]) (hu : IsUnit (φ (paddedRes p))) : (p.map φ).Separable := by
  have hder : (p.derivative.map φ).natDegree ≤ p.natDegree - 1 + 1 :=
    natDegree_map_le.trans ((natDegree_derivative_le p).trans (Nat.le_succ _))
  obtain ⟨a, b, _, _, he⟩ := exists_mul_add_mul_eq_C_resultant (p.map φ) (p.derivative.map φ)
    natDegree_map_le hder (Or.inr (Nat.succ_ne_zero _))
  rw [resultant_map_map] at he
  change _ = C (φ (paddedRes p)) at he
  rw [separable_def, derivative_map]
  refine ⟨C (hu.unit⁻¹).val * a, C (hu.unit⁻¹).val * b, ?_⟩
  rw [mul_assoc, mul_assoc, ← mul_add, mul_comm a, mul_comm b, he,
    ← _root_.map_mul, hu.val_inv_mul, _root_.map_one]

/-- Shrink the base at the reference point until the polynomial of
punctures is monic up to a unit, separable, and invertible at the
auxiliary coordinate. Its degree remains unchanged. -/
theorem normalize_at [IsDomain R] (π : R →+* ℂ) (p : R[X])
    (hd : (p.map π).natDegree = p.natDegree) (hn : p.map π ≠ 0)
    (hs : (p.map π).Separable) (ha : (p.map π).eval 1 ≠ 0) :
    ∃ d : R, π d ≠ 0 ∧ ∃ (q : (Localization.Away d)[X]) (u : (Localization.Away d)ˣ),
      q = p.map (algebraMap R _) * C u.val ∧ q.Monic ∧ q.Separable ∧
      IsUnit (q.eval 1) ∧ q.natDegree = p.natDegree := by
  have hl : π p.leadingCoeff ≠ 0 := by
    have hh := leadingCoeff_ne_zero.mpr hn
    rwa [leadingCoeff, hd, coeff_map] at hh
  have he : π (p.eval 1) ≠ 0 := by
    rwa [← eval_map_apply, _root_.map_one]
  let d := p.leadingCoeff * paddedRes p * p.eval 1
  have hπ : π d ≠ 0 := by
    unfold d
    rw [_root_.map_mul, _root_.map_mul]
    exact mul_ne_zero (mul_ne_zero hl (paddedRes_ne_zero π p hd hn hs)) he
  let _ : IsDomain (Localization.Away d) :=
    Localization.Away.isDomain (show d ≠ 0 from fun h => hπ (h ▸ π.map_zero))
  let φ := algebraMap R (Localization.Away d)
  have hd' : IsUnit (φ d) := IsLocalization.Away.algebraMap_isUnit d
  unfold d at hd'
  rw [_root_.map_mul, _root_.map_mul, IsUnit.mul_iff, IsUnit.mul_iff] at hd'
  obtain ⟨⟨hl', hr'⟩, he'⟩ := hd'
  let u := hl'.unit⁻¹
  refine ⟨d, hπ, p.map φ * C u.val, u, rfl, ?_, ?_, ?_, ?_⟩
  · rw [Monic.def, leadingCoeff_mul_C_of_isUnit u.isUnit,
      leadingCoeff_map_of_leadingCoeff_ne_zero φ hl'.ne_zero, mul_comm]
    exact hl'.val_inv_mul
  · exact (separable_map_of_paddedRes φ p hr').mul_unit (u.isUnit.map _)
  · rw [eval_mul, eval_C]
    have hu : IsUnit ((p.map φ).eval 1) := by
      rwa [← eval_map_apply, _root_.map_one] at he'
    exact hu.mul u.isUnit
  · rw [natDegree_mul_C_of_isUnit u.isUnit,
      natDegree_map_of_leadingCoeff_ne_zero φ hl'.ne_zero]

end SectionConjecture.LogBound.SeedEstimates.GeneratingLine
