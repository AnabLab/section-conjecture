import SectionConjecture.LogBound.ArcGates.Composite
import SectionConjecture.LogBound.FullRows.Leaf
import SectionConjecture.LogBound.OperandSheets.Banks
import SectionConjecture.LogBound.ScalarGates.PureLog

/-!
# The mixed last action on the placed ports

The last action in `trmean.tex` 22–31 first applies the shared scalar
operations and then the two arc steps. The pure logarithmic step uses its
own mode register and has the centre offset of `trchoice.tex` 61–72. The
arc steps of `trchoice.tex` 73–88 use two fresh mode registers and the
same labels. See `Proof-LastGates.md` §§2–3 and Addendum Proposition 44.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.OperandCosts

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds VolumeComparison Puiseux Groups
open OperandLetters OperandSheets FullRows ScalarGates
open ArcGates (ArcCentre arcGateUnit arcPairUnit)
open Equiv (Perm)
open scoped Classical

attribute [local instance] Banks.finite Banks.field Banks.number Banks.ports

/-- Put the composite arc action in the scalar port order, keeping the labels
and each of the three mode registers in their prescribed positions. -/
def terminalArcOrder (Λ : Type) (DP DA DB : ℕ) (R : Type) :
    (((Λ × Fin DA) × Fin DB) × (Fin DP × R)) ≃
      ((Λ × Fin DP) × (Fin DA × Fin DB × R)) where
  toFun := fun ⟨⟨⟨label, dA⟩, dB⟩, dP, r⟩ => ⟨⟨label, dP⟩, dA, dB, r⟩
  invFun := fun ⟨⟨label, dP⟩, dA, dB, r⟩ => ⟨⟨⟨label, dA⟩, dB⟩, dP, r⟩
  left_inv := by
    rintro ⟨⟨⟨label, dA⟩, dB⟩, dP, r⟩
    rfl
  right_inv := by
    rintro ⟨⟨label, dP⟩, dA, dB, r⟩
    rfl

variable {D : Design} {h o : ℕ}

/-- Charge the actual mixed last action to the budgets of the two arc steps
and the shared actions. The pure logarithmic step within the shared list is
priced directly from the two centre roots. The remaining shared actions may
include the ramp step after it.
The final identification transports the common scalar port order to the
chosen window (`trmean.tex` 22–31, `trchoice.tex` 61–88). -/
theorem last_carries_pure_arc_pair (A : Banks D h o) (i : Fin h) (dir : Bool)
    {N : ℕ} [NeZero N] {Λ H R Q₁ Q₂ : Type}
    [Fintype Λ] [DecidableEq Λ] [Fintype H] [DecidableEq H] [Fintype R] [DecidableEq R]
    [Fintype Q₁] [DecidableEq Q₁] [Fintype Q₂] [DecidableEq Q₂]
    (DP DA DB : ℕ) {ζ : A.K} (hζ : IsPrimitiveRoot ζ N)
    {T : (Unit → ZMod N) → Perm Λ} (hT : ∀ d d', T (d + d') = T d * T d')
    {P₁ : (Q₁ × ZMod N → ZMod N) → Perm Λ} (hP₁ : ∀ d d', P₁ (d + d') = P₁ d * P₁ d')
    {P₂ : (Q₂ × ZMod N → ZMod N) → Perm Λ} (hP₂ : ∀ d d', P₂ (d + d') = P₂ d * P₂ d')
    (a b : A.Kˣ) (mon₁ : Q₁ → Puiseux A.L A.K) (deg₁ : Q₁ → ℕ)
    (mon₂ : Q₂ → Puiseux A.L A.K) (deg₂ : Q₂ → ℕ) (p m q : ArcCentre A.L A.K)
    {s₁ s₂ sBefore sAfter : GrowthBudget A.K A.e}
    (first : Stored A.ι s₁ (upU A.ι (arcGateUnit DA hζ hP₁ hT mon₁ deg₁ p m)))
    (second : Stored A.ι s₂ (upU A.ι (arcGateUnit DB hζ hP₂ hT mon₂ deg₂ m q)))
    {earlier later : Air A.L qbar ((Λ × Fin DP) × (Fin DA × Fin DB × R))}
    (earlierStored : Stored A.ι sBefore earlier) (laterStored : Stored A.ι sAfter later)
    (ports : H × ((Λ × Fin DP) × (Fin DA × Fin DB × R)) ≃ (A.B i).Leg)
    (perm : Equiv.Perm (A.B i).Leg)
    (gate : (A.row i).last dir = downU A.ι (lastGate ports
      (glReindex (terminalArcOrder Λ DP DA DB R)
          (glTens (upU A.ι (arcPairUnit DA DB hζ hP₁ hP₂ hT mon₁ deg₁ mon₂ deg₂ p m q),
            (1 : Air A.L qbar (Fin DP × R)))) *
        (later * (glTens (upU A.ι (pureUnit A.L DP hζ hT a b),
          (1 : Air A.L qbar (Fin DA × Fin DB × R))) * earlier))) perm)) :
    ((s₂.merge s₁).merge (sAfter.merge ((pureBudget A.K A.e N DP a b).merge sBefore))).Carries
      ((A.row i).last dir) := by
  have pure : Stored A.ι (pureBudget A.K A.e N DP a b)
      (upU A.ι (pureUnit A.L DP hζ hT a b)) := by
    rw [upU_pureUnit]
    exact stored_pureGate A.ι A.e DP hζ hT a b
  have arc := ArcGates.Stored.arcPair_wired DA DB hζ hP₁ hP₂ hT mon₁ deg₁ mon₂ deg₂ p m q
    (terminalArcOrder Λ DP DA DB R) first second
  have shared := laterStored.mul ((pure.kron_one (Y := Fin DA × Fin DB × R)).mul earlierStored)
  rw [gate]
  exact (stored_lastGate A.ι (arc.mul shared) ports perm).carries

end
end SectionConjecture.LogBound.OperandCosts
