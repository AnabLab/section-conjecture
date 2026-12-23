import SectionConjecture.LogBound.IntegralGerms.Evaluation
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# The marked root on every sheet

For §18 (`sec:code4`) and Lemma 21.5 (`lem:fixD`) construct formal
units to which [S]'s evaluation theorem applies. First extract the
constant root on the prescribed branch, then take a formal binomial
series in an argument with constant term zero.
-/

namespace SectionConjecture.LogBound.IntegralGerms

noncomputable section

open PowerSeries
open OAI.NumberTheory.Transcendence.PadicSchanuel.Radicals

variable {N : ℕ} [NeZero N] {v : AbsoluteValue ℂ ℝ} {z ζ : ℂ} {t : ℂ⟦X⟧}

private theorem normalized_root {u : ℂ⟦X⟧} (hu : constantCoeff u = 0) :
    ∃ f : ℂ⟦X⟧, constantCoeff f = 1 ∧ f ^ N = 1 + u := by
  let σ : ℂ⟦X⟧ →ₐ[ℂ] ℂ⟦X⟧ := substAlgHom (HasSubst.of_constantCoeff_zero' hu)
  let g := PowerSeries.binomialSeries ℂ (1 / (N : ℚ))
  have hg : g ^ N = 1 + X := by
    unfold g
    rw [binomialSeries_pow, div_mul_cancel₀ _ (by exact_mod_cast NeZero.ne N)]
    simpa using (binomialSeries_nat (A := ℂ) (R := ℚ) 1)
  have hσ : σ X = u := substAlgHom_X _
  refine ⟨σ g, ?_, ?_⟩
  · have hc : constantCoeff (σ g) = constantCoeff g := by
      have hs : σ g = g.subst u :=
        congrFun (coe_substAlgHom (HasSubst.of_constantCoeff_zero' hu)) g
      rw [hs]
      simpa using! constantCoeff_subst_of_constantCoeff_zero (a := u) hu g
    rw [hc]
    simp [g]
  · rw [← map_pow, hg, map_add, map_one, hσ]

/-- Lift the chosen constant root to a unit with prescribed N-th power. -/
theorem lift {r : ℂ} (hr : Branch N v z r) (ht : constantCoeff t = 1) :
    ∃ w : ℂ⟦X⟧ˣ, (w.val ^ N = 1 + C z * t) ∧ constantCoeff w.val = r := by
  let a := z / (1 + z)
  let u := C a * (t - 1)
  have hu : constantCoeff u = 0 := by simp [u,ht]
  obtain ⟨f,hf,he⟩ := normalized_root (N := N) hu
  have hc : constantCoeff (C r * f) = r := by rw [map_mul, constantCoeff_C, hf, mul_one]
  have hunit : IsUnit (C r * f) :=
    isUnit_iff_constantCoeff.mpr (by rw [hc]; exact isUnit_iff_ne_zero.mpr hr.ne)
  refine ⟨hunit.unit, ?_, hc⟩
  change (C r * f) ^ N = _
  have ha : C (1 + z) * C a = C z := by
    unfold a
    rw [← map_mul, mul_div_cancel₀ _ (plus_ne hr.small)]
  rw [mul_pow, ← map_pow, hr.pow, he, mul_add, mul_one]
  change C (1 + z) + C (1 + z) * (C a * (t - 1)) = _
  rw [← mul_assoc, ha, map_add, map_one]
  ring

namespace Sheets

/-- At a tame place the marked sheets exist for every normalized series. -/
theorem exists_sheets (hv : IsNonarchimedean v) (hN : v N = 1)
    (hζ : v ζ = 1) (hz : v z < 1) (ht : constantCoeff t = 1) :
    Nonempty (Sheets v N ζ z t) := by
  have h (b : ZMod N) : ∃ w : ℂ⟦X⟧ˣ,
      w.val ^ N = 1 + C (-(ζ ^ (-b).val) * z) * t ∧
      Branch N v (-(ζ ^ (-b).val) * z) (constantCoeff w.val) := by
    have hb : v (-(ζ ^ (-b).val) * z) < 1 := by
      rwa [map_mul, v.map_neg, map_pow, hζ, one_pow, one_mul]
    have hr := branchRoot_spec (N := N) (.inr ⟨hv,hN⟩) hb
    obtain ⟨w,hw,he⟩ := lift hr ht
    exact ⟨w,hw,by rw [he]; exact hr⟩
  choose w hw hb using h
  exact ⟨⟨w,hw,hb⟩⟩

/-- Specifying the constant branch determines the whole formal unit.
This also compares against sheets supplied by the geometric construction. -/
theorem unique (s s' : Sheets v N ζ z t) (b : ZMod N) : s.w b = s'.w b := by
  apply Units.ext
  apply eq_of_pow (N := N)
  · exact (s.marked b).unique (s'.marked b)
  · exact (s.marked b).ne
  · rw [s.power, s'.power]

end Sheets

end
end SectionConjecture.LogBound.IntegralGerms
