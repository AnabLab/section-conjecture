import SectionConjecture.LogBound.CurveAnchor.Winding
import SectionConjecture.LogBound.CurveAnchor.Endpoint

/-!
# Legendre transport with independently prescribed logarithms

On an analytic leg use the continuous lift of the initial logarithm.
The resulting change of the comparison matrix at the final ray is
measured by the Kummer shift.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.CurveAnchor.Legendre

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection
open Coefficients LegendreFamily PeriodLemmas.Kummer
open Matrix
open scoped unitInterval

attribute [local instance] etaleAnFacts PeriodSystems.TateCharacter.Theory.holds

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {D U : Hall} {e : Edge D.A U.A} {f : Pass U (line E).H} {s t v : D.Pt}
    {V : Panel 2 (line E).H Ix} {F : Frame V} {C : Coordinate e f}

/-- The unit on the face whose logarithm is used for the comparison. -/
def Coordinate.unitD (C : Coordinate e f) : D.Aˣ := (C.unit.map e.base).unit

namespace Endpoint
variable (P : Endpoint C F s) (Q : Endpoint C F t) (R : Endpoint C F v)

/-- The Kummer shift of the unit between the chosen logarithms. -/
def κ (r : D.Route s t) : ℚ_[2] := shift 2 C.unitD P.log Q.log r

lemma log_point : Log (D.seat s) C.unitD P.log := CurveAnchor.log_point P.exp

lemma continuous_κ : Continuous (P.κ Q) :=
  PadicInt.isOpenEmbedding_coe.continuous.comp
    (KummerPanel.continuous_shift (p := 2) P.log_point Q.log_point)

lemma κ_trans (r : D.Route s t) (q : D.Route t v) :
    P.κ R (r.trans q) = Q.κ R q + ((D.chi 2 q).val : ℚ_[2]) * P.κ Q r := by
  unfold κ
  rw [shift_trans 2 P.log_point Q.log_point R.log_point, PadicInt.coe_add, PadicInt.coe_mul,
    Hall.chi, dite_eq_left PeriodSystems.TateCharacter.Theory.holds]
  rfl

variable [Current]

lemma continuous_tr : Continuous (P.tr Q) := Corrected.continuous_tr _ _ _

lemma tr_trans (r : D.Route s t) (q : D.Route t v) :
    P.tr R (r.trans q) = Q.tr R q * P.tr Q r := Corrected.tr_trans _ _ _ _ _ _

local notation "ι" => GeneralLinearGroup.map (n := Ix) (algebraMap ℚ ℚ_[2])

lemma tr_translate (k : ℤ) (r : D.Route s t) :
    P.tr (Q.translate k) r = ι (F.T ^ k) * P.tr Q r := by
  change ι (F.T ^ k * Q.B) * _ * _ = ι (F.T ^ k) * (ι Q.B * _ * _)
  rw [map_mul, mul_assoc, mul_assoc, mul_assoc (ι Q.B)]
  rfl

lemma tr_continuation (p : Path s t) (c : I → ℂ) (hc : Continuous c)
    (hp : ∀ i, Complex.exp (c i) = p i (e.base C.u)) (h : c 0 = P.log) (k : c 1 = Q.log) :
    P.tr Q (D.sail ⟦p⟧) = 1 := by
  have a := P.changes
  have b := Q.changes
  rw [← h] at a
  rw [← k] at b
  have m := C.analytic _ _ F p c hc hp a b
  unfold tr Corrected.tr Corrected.along
  erw [m, mul_inv_cancel]

/-- Sign of the analytic leg. The root shift measures the additional
turns at the end, so the return to the prescribed marking is inverse. -/
theorem tr_sail (p : Curves.πpath s t) :
    (P.tr Q (D.sail p)).val = 1 - P.κ Q (D.sail p) • F.N₂ := by
  induction p with
  | mk p =>
    obtain ⟨c,k,hc,hp,h0,h1,hκ⟩ := winding (y := C.unitD) p P.exp Q.exp
    have h := tr_continuation P (Q.translate k) p c hc hp h0 h1
    rw [tr_translate] at h
    have e : P.tr Q (D.sail ⟦p⟧) = ι (F.T ^ (-k)) := by
      rw [_root_.zpow_neg, map_inv]
      exact eq_inv_of_mul_eq_one_right h
    erw [e, F.power₂, κ, hκ, Int.cast_neg, neg_smul, ← sub_eq_add_neg]
    simp

end Endpoint
end SectionConjecture.LogBound.CurveAnchor.Legendre
