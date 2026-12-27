import OAI.NumberTheory.Transcendence.IteratedPeriods.AntipodalFiltrations
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Polarizations.PolarizedVariations
import SectionConjecture.LogBound.LegendreBlock.Variation

/-!
# The same marked coefficient as an integral Hodge system

The antipodal identity identifies the conjugate of the complementary
step with the kernel of the Hodge projector. This gives the genuine
pure Hodge structure with the coefficient's flag on every fibre.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LegendreBlock

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink Coefficients
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Groups Matrix
open MumfordTate.Spec IteratedPeriods

variable {n : Type} [Fintype n] [DecidableEq n]
    {B : Pairing n} {w : ℤ} {F : Filtration n}

/-- At the unique weight, the two steps are the image and kernel
of the same projector. -/
theorem opposed (h : Antipodal B w F) :
    IsOpposed (stepW (n → ℂ) w) F (fun q => conjSub (F q)) where
  monoW := stepW_mono ..
  antiF := h.1.anti
  antiG := fun _ _ he => conjSub.monotone (h.1.anti he)
  botW := ⟨w - 1, ite_eq_right (by omega)⟩
  topW := ⟨w, ite_eq_left le_rfl⟩
  botF := ⟨_, h.1.bot⟩
  topF := ⟨_, h.1.top⟩
  botG := ⟨_, by rw [h.1.bot, map_bot]⟩
  topG := ⟨_, by rw [h.1.top, map_top]⟩
  disjoint k p q he := by
    rcases lt_trichotomy w k with l|rfl|l
    · rw [stepW.eq_def _ _ (k - 1), ite_eq_left (by omega)]
      exact le_top
    · rw [stepW.eq_def _ _ (w - 1), ite_eq_right (by omega), stepW, ite_eq_left le_rfl,
        top_inf_eq, top_inf_eq, bot_sup_eq, bot_sup_eq, show q = w - p + 1 by omega]
      rintro x ⟨hx, hy⟩
      exact (h.1.proj p).fix x hx |>.symm.trans ((h.mem_iff x).mp hy)
    · rw [stepW.eq_def _ _ k, ite_eq_right (not_le.mpr l), bot_inf_eq, sup_bot_eq]
      exact inf_le_left
  spanning k p q he := by
    rcases lt_trichotomy w k with l|rfl|l
    · rw [stepW.eq_def _ _ (k - 1), ite_eq_left (by omega), top_sup_eq, top_sup_eq]
      exact le_top
    · rw [stepW.eq_def _ _ (w - 1), ite_eq_right (by omega), stepW, ite_eq_left le_rfl,
        top_inf_eq, top_inf_eq, bot_sup_eq, show q = w - p + 1 by omega]
      intro x _
      refine Submodule.mem_sup.mpr ⟨_, (h.1.proj p).mem x, x - B.P F p *ᵥ x,
        (h.mem_iff _).mpr ?_, add_sub_cancel ..⟩
      rw [mulVec_sub, (h.1.proj p).fix _ ((h.1.proj p).mem x), sub_self]
    · rw [stepW.eq_def _ _ k, ite_eq_right (not_le.mpr l)]
      exact bot_le

/-- A pure fibre in the original marking. -/
def fibre (h : Antipodal B w F) : MHS n where
  W := stepW _ w
  F := F
  defined_W k := by
    rw [stepW]
    split
    · exact definedOver_sub_top
    · exact definedOver_sub_bot
  opposed := opposed h

variable {H : Hall} {R : Coeff H n}

/-- No change of the arithmetic local system or of its flag. -/
def system (h : R.Good) : HodgeSystem 2 H n where
  toArithmeticSystem := R.toArithmeticSystem
  fiber x := fibre (h.anti x)
  weight _ _ := rfl
  morph x y e := by
    refine ⟨isRationalPoint_matrix_iff_range.mpr ⟨_, rfl⟩, ?_, ?_⟩
    · intro k
      change (stepW _ R.w k).map _ ≤ stepW _ R.w k
      rw [stepW]
      split
      · exact le_top
      · rw [Submodule.map_bot]
    · intro p
      change (R.flag x p).map _ ≤ R.flag y p
      rw [Coeff.flag, Coeff.flag, h.P_eq x y e, Units.val_mul, push_mul]
      exact le_rfl

/-- The full horizontal polarized variation on the same integral
lattice, given rationality of the phased form. -/
theorem integral (h : R.Good)
    (rat : IsRationalPoint ℚ (Complex.I ^ R.w • R.B.Q)) :
    (system h).IntegralVariation R.w where
  integral := h.integral
  bettiIntegral := h.bettiIntegral
  horizontal := by
    intro D _ _ _ g x c a
    exact h.horizontal (g := g) (x := x) ⟨c, a⟩
  polar := ⟨R.B, fun _ _ => rfl, rat, h.sound.isom, h.anti⟩

end
end SectionConjecture.LogBound.LegendreBlock
