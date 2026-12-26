import SectionConjecture.LogBound.KummerPanel.Growth
import OAI.AlgebraicGeometry.ZilberPink.Period.TateLevel
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.CompatibleMaps

/-!
# The Kummer lattice at level four

Multiply the Betti loop basis vector by four, keeping the path basis vector
and the de Rham basis fixed. Thus the column coordinates change by
`diag(1/4, 1)`. The monodromy translation becomes a multiple of four, and
the cyclotomic diagonal reduces to one when the base field contains `I`.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.KummerPanel

open Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems
open PeriodLemmas.Kummer PeriodSystems.TateCharacter
open OAI.AlgebraicGeometry.ZilberPink

variable {H : Hall}

/-- Change the rational Betti coordinates and the corresponding dyadic coordinates together. -/
def changeBasis {n : Type} [Fintype n] [DecidableEq n]
    (V : ArithmeticSystem 2 H n) (B : GL n ℚ) : ArithmeticSystem 2 H n where
  tr s t r := MulAut.conj (GeneralLinearGroup.map (algebraMap ℚ ℚ_[2]) B) (V.tr s t r)
  shift s t e := MulAut.conj B (V.shift s t e)
  continuous_tr s t := (continuous_const.mul (V.continuous_tr s t)).mul continuous_const
  tr_trans s t u r r' := by rw [V.tr_trans, map_mul]
  tr_sail s t q := by rw [V.tr_sail, map_one]
  tr_dock s t e := by rw [V.tr_dock]; simp only [MulAut.conj_apply, map_mul, map_inv]

/-- From old to new Betti coordinates. -/
def fourth : GL (Fin 2) ℚ := lowerUnit (Units.mk0 (1 / 4) (by norm_num)) 0

lemma map_fourth {K : Type} [Field K] [CharZero K] :
    fourth.val.map (algebraMap ℚ K) = !![1 / 4, 0; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [fourth]

private lemma conjugate_lower {K : Type} [Field K] [CharZero K] (a : Kˣ) (c : K) :
    MulAut.conj (GeneralLinearGroup.map (algebraMap ℚ K) fourth) (lowerUnit a c) =
      lowerUnit a (4 * c) := by
  rw [MulAut.conj_apply]
  apply Units.ext
  have h : ((GeneralLinearGroup.map (algebraMap ℚ K) fourth)⁻¹).val = !![4, 0; 0, 1] := by
    rw [← map_inv]
    change (fourth⁻¹).val.map (algebraMap ℚ K) = _
    change (!![((1 / 4 : ℚ)⁻¹), 0; -(1 / 4 : ℚ)⁻¹ * 0, 1] : Matrix _ _ ℚ).map _ = _
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num
  rw [Units.val_mul, Units.val_mul, h]
  change fourth.val.map (algebraMap ℚ K) * _ * _ = _
  rw [map_fourth]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

variable {y : H.Aˣ} {z : C(H.Mark, ℂ)} (hz : ∀ s, Complex.exp (z s) = H.eval s y)
include hz

/-- The rescaled dyadic system. -/
def fourSystem : ArithmeticSystem 2 H (Fin 2) := changeBasis (system hz) fourth

theorem fourSystem_shift (s t : H.Mark) (e : H.loc s = H.loc t) :
    (fourSystem hz).shift s t e = lowerUnit 1 (4 * (deck hz s t e : ℚ)) := by
  change MulAut.conj fourth (lowerUnit 1 _) = _
  have h : GeneralLinearGroup.map (algebraMap ℚ ℚ) fourth = fourth := by
    ext i j
    simp
  exact h ▸ conjugate_lower (K := ℚ) 1 (deck hz s t e)

omit hz in
/-- Integral representative of the rescaled transport. -/
def fourTr (s t : H.Mark) (r : H.Route (H.loc s) (H.loc t)) : GL (Fin 2) ℤ_[2] :=
  lowerUnit (scale 2 r)⁻¹
    (4 * (-(((scale 2 r)⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) * shift 2 y (z s) (z t) r))

theorem fourSystem_tr (s t : H.Mark) (r : H.Route (H.loc s) (H.loc t)) :
    (fourSystem hz).tr s t r =
      GeneralLinearGroup.map (algebraMap ℤ_[2] ℚ_[2]) (fourTr (y := y) (z := z) s t r) := by
  unfold fourSystem changeBasis system intTr fourTr
  simp only [map_lowerUnit, conjugate_lower, map_mul, map_ofNat]

/-- The rescaled transports are the identity modulo four. -/
theorem fourSystem_level (hi : Complex.I ∈ H.E) :
    Period.LevelFour (fourSystem hz) := by
  apply Period.LevelFour.iff_red.mpr
  intro s t r
  refine ⟨fourTr (y := y) (z := z) s t r, (fourSystem_tr hz s t r).symm, ?_⟩
  have hc : PadicInt.toZModPow 2 (scale 2 r : ℤ_[2]) = 1 := by
    have e := Period.chi_four hi r
    rw [Hall.chi, dite_eq_left Theory.holds] at e
    exact e
  have hci : PadicInt.toZModPow 2 (((scale 2 r)⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) = 1 := by
    have h := congrArg (PadicInt.toZModPow 2) (Units.inv_mul (scale 2 r))
    simpa only [map_mul, hc, mul_one, map_one] using h
  have h4 : (4 : ZMod (2 ^ 2)) = 0 := by decide
  change GeneralLinearGroup.map (PadicInt.toZModPow 2) (fourTr _ _ _) = 1
  rw [fourTr, map_lowerUnit, map_mul, map_ofNat, h4, zero_mul, ← lowerUnit_one]
  congr 1
  exact Units.ext hci

omit hz in
private lemma kummer_hom {w w' : ℂ} {B : Matrix (Fin 2) (Fin 2) ℚ}
    (hB : B 0 1 = 0) (a : ℂ)
    (hF : B.map (algebraMap ℚ ℂ) *ᵥ ![tatePeriod, w] = a • ![tatePeriod, w']) :
    (kummerMHS w).IsHom (kummerMHS w') (B.map (algebraMap ℚ ℂ)) := by
  refine ⟨isRationalPoint_matrix_iff_range.mpr ⟨_, rfl⟩, fun n => ?_, fun p => ?_⟩
  · change (kW n).map _ ≤ kW n
    unfold kW
    split_ifs
    · rw [Submodule.map_bot]
    · rintro _ ⟨v, hv, rfl⟩
      rw [SetLike.mem_coe, mem_lineW] at hv
      rw [mem_lineW]
      simp [mulVec, dotProduct, Fin.sum_univ_two, hv, hB]
    · exact le_top
  · change (kF w p).map _ ≤ kF w' p
    unfold kF
    split_ifs
    · exact le_top
    · rw [Submodule.map_le_iff_le_comap, Submodule.span_singleton_le_iff_mem,
        Submodule.mem_comap, Matrix.mulVecLin_apply, hF]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    · rw [Submodule.map_bot]

/-- New loop period. -/
def quarterPeriod : ℂˣ := Units.mk0 (tatePeriod / 4) (div_ne_zero tatePeriod_ne_zero (by norm_num))

/-- The Kummer panel with period columns `(τ/4,z)` and `(0,1)`. Its Hodge line
can equivalently be generated by `(τ,4z)`, so the original fibre construction applies. -/
def fourPanel : Panel 2 H (Fin 2) where
  toArithmeticSystem := fourSystem hz
  fiber s := kummerMHS (4 * z s)
  weight s t := (kummerMHS_W (4 * z s)).trans (kummerMHS_W (4 * z t)).symm
  morph s t e := by
    rw [fourSystem_shift]
    refine kummer_hom (B := (lowerUnit 1 (4 * (deck hz s t e : ℚ))).val) rfl 1 ?_
    rw [deck_spec hz s t e]
    ext i
    fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]
    ring
  P s := lowerUnit quarterPeriod (z s)
  P_eq s t e := by
    rw [fourSystem_shift, map_lowerUnit, lowerUnit_mul, deck_spec hz s t e]
    congr 1
    · simp
    · simp [quarterPeriod]
      ring

lemma fourPanel_P (s : H.Mark) : ((fourPanel hz).P s).val = !![tatePeriod / 4, 0; z s, 1] := rfl

theorem fourPanel_moderate : Coefficients.Moderate (fourPanel hz).P :=
  moderate_lower hz quarterPeriod

/-- The change of Betti coordinates leaves the de Rham frame unchanged. -/
def rescale : (kummerPanel hz).Map (fourPanel hz) where
  β := fourth.val
  ar s t r := by
    let B := GeneralLinearGroup.map (algebraMap ℚ ℚ_[2]) fourth
    change (MulAut.conj B ((system hz).tr s t r)).val * B.val =
      B.val * ((system hz).tr s t r).val
    rw [← Units.val_mul, MulAut.conj_apply, inv_mul_cancel_right, Units.val_mul]
  morph s := by
    refine kummer_hom (w := z s) (w' := 4 * z s) (B := fourth.val) rfl (1 / 4) ?_
    rw [map_fourth]
    ext i
    fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]
  dR := 1
  comm s := by
    rw [map_fourth, fourPanel_P, kummerPanel_P, val_periodGL]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    ring

theorem rescale_epi : (rescale hz).Epi := mulVec_surjective_iff_isUnit.mpr fourth.isUnit

theorem rescale_mono : (rescale hz).Mono := mulVec_injective_of_isUnit fourth.isUnit

/-- The unit sub-panel is carried to a unit sub-panel in the new coordinates. -/
theorem fourPanel_unit : ((rescale hz).comp (unitMap hz)).Mono :=
  Panel.Map.mono_comp (rescale_mono hz) (unitMap_mono hz)

end SectionConjecture.LogBound.KummerPanel
