import SectionConjecture.LogBound.FormalExtension.Blocks
import SectionConjecture.LogBound.InverseChart.ScaledSystem

/-!
# Rescaling on a coordinate subspace

Trperiod 779–815. A formal series homogeneous of weight one under
doubling is linear. This will identify the restriction of the
logarithm to the vector subgroup.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.FormalExtension

noncomputable section

open MvPowerSeries InverseChart

variable {k J T : Type} [Field k]

theorem linear_of_double [CharZero k] {f g : MvPowerSeries J k}
    (hf : scale J 2 f = f + f) (hg : scale J 2 g = g + g)
    (hl : ∀ i, coeff (Finsupp.single i 1) f = coeff (Finsupp.single i 1) g) :
    f = g := by
  ext d
  by_cases h : d.degree = 1
  · obtain ⟨i, rfl⟩ : d ∈ Set.range fun i => Finsupp.single i 1 := by
      rw [Finsupp.range_single_one]
      exact h
    exact hl i
  have hn : (2 : k) ^ d.degree ≠ 2 := by
    intro he
    have he' : (2 : ℕ) ^ d.degree = 2 := by exact_mod_cast he
    exact h ((pow_right_strictMono₀ (by decide : 1 < (2 : ℕ))).injective
      (he'.trans (pow_one _).symm))
  have hz (w : MvPowerSeries J k) (hw : scale J 2 w = w + w) : coeff d w = 0 := by
    have he := congrArg (coeff d) hw
    rw [scale_coeff, map_add, ← two_mul] at he
    exact (mul_eq_zero.mp (show ((2 : k) ^ d.degree - 2) * coeff d w = 0 by
      rw [sub_mul, he, sub_self])).resolve_left (sub_ne_zero.mpr hn)
  exact (hz f hf).trans (hz g hg).symm

theorem scale_subst [Finite J] {a : J → MvPowerSeries T k}
    (ha : ∀ i, constantCoeff (a i) = 0) (c : k) (f : MvPowerSeries J k) :
    scale T c (subst a f) = subst (fun i => scale T c (a i)) f := by
  simp only [scale, rescaleAlgHom, substAlgHom_apply]
  exact subst_comp_subst_apply (hasSubst_of_constantCoeff_zero ha) (HasSubst.smul_X _) f

theorem restrict_subst [Finite J] (e : T ↪ J) (f : MvPowerSeries J k) :
    killCompl e f = subst (fun i => killCompl e (X (R := k) i)) f := by
  have h := killCompl_subst e (HasSubst.X (S := k)) f
  rw [show subst (fun i => (X i : MvPowerSeries J k)) f = f from congrFun subst_self _] at h
  exact h

end
end SectionConjecture.LogBound.FormalExtension
