import SectionConjecture.LogBound.LeafColumns.Through
import SectionConjecture.LogBound.LeafColumns.Variation

/-!
# A finite leaf with continuous sampling

Trwindow 209–221. The motion is a single action on all factors.
The input lies in the unpadded hall and the tray is left free.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LeafColumns

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit
open HodgeBounds VolumeComparison Groups Matrix LeafPlacement
open scoped Alphabet Kronecker

open Filter Topology HodgeBounds.FourierGates LeafGates

variable {ι : Type} {F : Pod ι} {X Y : Safe F.C.mood}

/-- Data of a single physical leaf before the board is selected. -/
structure Source [OperatorBounds] (F : Pod ι) (X : Safe F.C.mood) where
  x : Hall F.C X
  f : (ι → Spin) → Mov X X
  tracks : Tracks F f
  fluid : Fluid F.b.U (fun t => (f t).act F.C x)

namespace Source
variable [OperatorBounds]

/-- Reference letters have the identity gate and a constant phase function. -/
def fixed (x : Hall F.C X) : Source F X where
  x := x
  f := fun _ => Mov.ident X
  tracks := Tracks.identity F X
  fluid := Still.fluid (fun _ _ => rfl) _

end Source

open HodgeBounds.DiagramBounds SeedEstimates

variable [Digit] {L : Type} [Field L] {P : SeedTable} {Y : Type}
    [PeriodBounds.Alphabet Y] {p : Pile} {k : ℝ}
    {ℓ : PrescribedBranch L} {σ : L →+* ℂ} {M : ℕ → Reg ℕ}
    {g : ∀ n, (counter k M n).GateEvaluation P (Fleet Bool L)}

/-- The moving leaf uses the prescribed fleet at the indicated replica. -/
def moving [OriginalSpaceLaws] {c : GateScale k} {n : ℕ}
    (hr : Rates (counter k M n) c.pod ℓ σ (g n)) (hv : GateModulus c ℓ σ g)
    (a : SeedLeaf P Y p) : Source c.pod (((counter k M n).table Y p).safe c.pod.C.mood) where
  x := before (counter k M n) c.pod.C a
  f := follow (counter k M n) c.pod ℓ σ (g n) a
  tracks := tracks hr a
  fluid := fluid_of_modulus ℓ σ hv a n

end
end SectionConjecture.LogBound.LeafColumns
