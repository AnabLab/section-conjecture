import SectionConjecture.LogBound.IntegralGerms.Evaluation
import OAI.NumberTheory.Transcendence.PadicSchanuel.FourierFrames.RootExpansions

/-!
# The marked root on every sheet

For §18 (`sec:code4`) and Lemma 21.5 (`lem:fixD`) construct formal
units to which [S]'s evaluation theorem applies. Choose the constant root on the
prescribed branch, then use [S]'s formal lift with this residue.
-/

namespace SectionConjecture.LogBound.IntegralGerms

noncomputable section

open PowerSeries
open OAI.NumberTheory.Transcendence.PadicSchanuel.FourierFrames
open OAI.NumberTheory.Transcendence.PadicSchanuel.Radicals

variable {N : ℕ} [NeZero N] {v : AbsoluteValue ℂ ℝ} {z ζ : ℂ} {t : ℂ⟦X⟧}

/-- Lift the chosen constant root to a unit with prescribed N-th power. -/
theorem lift {r : ℂ} (hr : Branch N v z r) (ht : constantCoeff t = 1) :
    let w := rootSeries N (1 + C z * t) r
    w.val ^ N = 1 + C z * t ∧ constantCoeff w.val = r := by
  have he : r ^ N = constantCoeff (1 + C z * t) := by
    rw [map_add, map_one, map_mul, constantCoeff_C, ht, mul_one, hr.pow]
  exact (rooted_spec hr.ne he).symm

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
    obtain ⟨hw,he⟩ := lift hr ht
    exact ⟨_,hw,by rw [he]; exact hr⟩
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
