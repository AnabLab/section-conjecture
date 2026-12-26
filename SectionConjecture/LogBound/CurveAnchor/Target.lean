import SectionConjecture.LogBound.CurveAnchor.Difference
import SectionConjecture.LogBound.KummerPanel.Panel
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PeriodOperations

/-!
# Target of the Kummer quotient after base change

Read both the cyclotomic character and the shift on the original route
of the face. The marking of the logarithm is pulled through both passes.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.CurveAnchor

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open PeriodLemmas.Kummer KummerPanel

variable {S H D : Hall} {y : S.Aˣ} {z : C(S.Mark, ℂ)}
    (hz : ∀ s, Complex.exp (z s) = S.eval s y)

private lemma scale_image (p : Pass D S) (s t : D.Mark) (r : D.Route (D.loc s) (D.loc t)) :
    scale 2 (p.sendLift s t r) = scale 2 r := by
  have h := p.chi_sendLift (p := 2) s t r
  simp only [Hall.chi, dite_eq_left PeriodSystems.TateCharacter.Theory.holds] at h
  exact h

include hz

lemma exp_image (p : Pass D S) (s : D.Mark) :
    Complex.exp (z (p.lift s)) = D.loc s (Units.map p.ψ.toMonoidHom y) := by
  rw [hz, p.eval_lift]
  rfl

/-- Dyadic transport of the actual twice-pulled Kummer panel. -/
theorem target_tr (p : Pass H S) (g : Pass D H) (s t : D.Mark)
    (r : D.Route (D.loc s) (D.loc t)) :
    let χ : ℚ_[2] := (((scale 2 r)⁻¹ : ℤ_[2]ˣ) : ℤ_[2])
    let q := p.comp g
    ((((kummerPanel hz).pull p).pull g).tr s t r).val =
      !![χ, 0; -χ * (shift 2 (Units.map q.ψ.toMonoidHom y)
        (z (q.lift s)) (z (q.lift t)) r : ℚ_[2]), 1] := by
  let q := p.comp g
  change ((kummerPanel hz).tr (q.lift s) (q.lift t)
    (p.sendLift (g.lift s) (g.lift t) (g.sendLift s t r))).val = _
  rw [← Pass.comp_sendLift, kummerPanel_tr, dyadicTr, scale_image]
  have h := shift_image q.toHom (q.loc_lift s).symm (q.loc_lift t).symm
    (u := y) rfl (exp_image hz q s) (exp_image hz q t) r
  unfold Pass.sendLift
  rw [h]

end SectionConjecture.LogBound.CurveAnchor
