import SectionConjecture.LogBound.PassiveWindows.JointCast

/-!
# A change of the moving coordinates of a joint reference

Trmark 306–319 and trmean 23–35. The input joint expression may mix
the two alphabets. After casting it, a change of moving coordinates
acts on the moving output alone, fixing the ancillas and mode slots.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PassiveWindows.JointCast

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Circuit CAT Presentation
open HodgeBounds RecoveryOrders
open scoped Alphabet

variable [Digit] [OperatorBounds] [Stabilize.{1,1}]
    {A : Arena} {G : Glow A} {F : ThermalInput} {S : Mask (Safe F.C.mood)}
    (r s : RecoveryOrders G F S)
    {X Y : Type} [PeriodBounds.Alphabet X] [PeriodBounds.Alphabet Y] {P Q : SeedTable}
    (d : SeedPreparation P X) (e : SeedPreparation Q Y)

/-- In the chart on the left, first use the given joint identification
and then change the moving coordinates by ρ. The same change on the
cast reference is applied once per replica of the active register. -/
theorem warm_post_left (n : ℕ) {Z : Type} [PeriodBounds.Alphabet Z] (b : SeedExpr Z)
    (E : Z ≃ X × Y) (ρ : Equiv.Perm X) :
    warm r s d e n (.perm (E.trans (ρ.prodCongr (Equiv.refl Y))) b) =
      run (AdmissibleGate.perm (X := r.table n (X × d.W) d.pile)
        (Y := r.table n (X × d.W) d.pile)
        ((r.K n).send d.pile (ρ.prodCongr (Equiv.refl d.W))) ⨷
          (idG : s.table n (Y × e.W) e.pile ⇝ s.table n (Y × e.W) e.pile))
        (warm r s d e n (.perm E b)) := by
  unfold JointCast.warm
  dsimp only
  rw [ArithmeticPlans.warm_perm, ArithmeticPlans.warm_perm]
  state_circuit
  hatch!
  intro i x
  rfl

end
end SectionConjecture.LogBound.PassiveWindows.JointCast
