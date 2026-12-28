import SectionConjecture.LogBound.PeriodFlags.JetOrdinary
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.SystemMaps

/-!
# Negative Tate twists from a single Kummer coordinate

The path line in the Kummer panel is a copy of the tensor unit. Projection
onto the loop coordinate realizes its quotient as the Tate line of weight
two. Tensoring the quotient and reindexing the singleton basis gives all
the negative Tate twists in the same collection of generators.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound

open Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems
open PeriodLemmas.Kummer PeriodSystems.TateCharacter

variable {H : Hall}

namespace KummerPanel

private theorem loop_morph (w : ℂ) :
    (kummerMHS w).IsHom (MHS.step Unit 1)
      ((Matrix.single () (0 : Fin 2) (1 : ℚ)).map (algebraMap ℚ ℂ)) := by
  refine ⟨isRationalPoint_matrix_iff_range.mpr ⟨_, rfl⟩, fun n => ?_, fun p => ?_⟩
  · change (kW n).map _ ≤ stepW (Unit → ℂ) (1 + 1) n
    by_cases hn : 2 ≤ n
    · rw [stepW, if_pos (show (1 : ℤ) + 1 ≤ n by omega)]
      exact le_top
    · have hle : kW n ≤ lineW := by
        unfold kW
        split_ifs <;> first | exact bot_le | exact le_rfl | omega
      rw [stepW, if_neg (show ¬ (1 : ℤ) + 1 ≤ n by omega)]
      rintro _ ⟨v, hv, rfl⟩
      have hv0 := mem_lineW.mp (hle hv)
      rw [Submodule.mem_bot]
      funext u
      cases u
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.single_apply, hv0]
  · change (kF w p).map _ ≤ stepF (Unit → ℂ) 1 p
    by_cases hp : p ≤ 1
    · rw [stepF, if_pos hp]
      exact le_top
    · rw [kF_of_two_le (show 2 ≤ p by omega), Submodule.map_bot]
      exact bot_le

variable {y : H.Aˣ} {z : C(H.Mark, ℂ)} (hz : ∀ s, Complex.exp (z s) = H.eval s y)

set_option maxHeartbeats 400000 in
/-- Quotient by the path line. The same row projects onto the loop in
Betti coordinates and onto the logarithmic form in de Rham coordinates. -/
def loopMap : (kummerPanel hz).Map (Panel.tate 2 H (-1)) where
  β := Matrix.single () 0 1
  dR := Matrix.single () 0 1
  ar s t r := by
    have hc : H.chi 2 r = scale 2 r := by
      rw [Hall.chi, dite_eq_left Theory.holds] <;> rfl
    have ht : ((Panel.tate 2 H (-1)).tr s t r).val =
        algebraMap ℤ_[2] ℚ_[2] ((scale 2 r)⁻¹).val • (1 : Matrix Unit Unit ℚ_[2]) := by
      change (scalarPadic Unit (H.chi 2 r ^ (-1 : ℤ))).val = _
      rw [scalarPadic_val, _root_.zpow_neg_one, hc]
    rw [ht, kummerPanel_tr]
    apply Matrix.ext
    intro u i
    cases u
    fin_cases i <;> simp [Matrix.mul_apply, Matrix.single_apply, dyadicTr, PadicInt.algebraMap_apply]
    apply inv_eq_of_mul_eq_one_right
    rw [← PadicInt.coe_mul, Units.mul_inv, PadicInt.coe_one]
  morph s := by
    change (kummerMHS (z s)).IsHom (MHS.step Unit (-(-1))) _
    rw [neg_neg]
    exact loop_morph (z s)
  comm s := by
    rw [Panel.tate, Panel.powers_P, scalar_val, neg_neg, zpow_one, val_tatePeriodUnit,
      kummerPanel_P, val_periodGL]
    apply Matrix.ext
    intro u i
    cases u
    fin_cases i <;> simp [Matrix.mul_apply, Matrix.single_apply]

theorem loopMap_epi : (loopMap hz).Epi := by
  intro v
  refine ⟨Pi.single (0 : Fin 2) (v ()), ?_⟩
  funext u
  cases u
  simp [loopMap, Matrix.mulVec, dotProduct, Matrix.single_apply]

end KummerPanel

namespace PeriodFlags

open KummerPanel

variable {h : ℕ} {I : Type} [DecidableEq I] [Fintype I]
    {Y : Panel 2 H I} {Z : Fin h → Panel 2 H (Fin 2)}

/-- The tensor product of Tate lines has the sum of their exponents. -/
theorem Built.tate_add {a b : ℤ} (ha : Built Y Z (Panel.tate 2 H a))
    (hb : Built Y Z (Panel.tate 2 H b)) : Built Y Z (Panel.tate 2 H (a + b)) := by
  have e := Panel.ReindexedSystem.powers 2 H a b (Equiv.punitProd Unit : Unit × Unit ≃ Unit)
  exact Built.quot e.map e.epi (Built.tensor ha hb)

/-- One negative Tate line generates each nonpositive twist. -/
theorem Built.tate_neg (hb : Built Y Z (Panel.tate 2 H (-1))) (R : ℕ) :
    Built Y Z (Panel.tate 2 H (-(R : ℤ))) := by
  induction R with
  | zero => rw [Nat.cast_zero, neg_zero]; exact Built.unit
  | succ n ih => rw [Nat.cast_succ, neg_add]; exact ih.tate_add hb

variable (Y) {y : Fin h → H.Aˣ} {z : Fin h → C(H.Mark, ℂ)}
    (hz : ∀ j s, Complex.exp (z j s) = H.eval s (y j))

/-- A single available coordinate suffices, even though its Betti loop
was rescaled when imposing the level-four condition. -/
theorem built_tate_neg_one (j : Fin h) :
    Built Y (fun i => fourPanel (hz i)) (Panel.tate 2 H (-1)) :=
  Built.quot (loopMap (hz j)) (loopMap_epi (hz j))
    (Built.sub (rescale (hz j)) (rescale_mono (hz j)) (Built.coordinate j))

/-- The Tate factor for the order-`R` jet is built from its own generators. -/
theorem built_tate_neg (hh : 0 < h) (R : ℕ) :
    Built Y (fun i => fourPanel (hz i)) (Panel.tate 2 H (-(R : ℤ))) :=
  (built_tate_neg_one Y hz ⟨0, hh⟩).tate_neg R

end PeriodFlags

end SectionConjecture.LogBound
