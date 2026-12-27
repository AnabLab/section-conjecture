import SectionConjecture.LogBound.PriceChange.FixedTerminal
import SectionConjecture.LogBound.PriceChange.FixedBanks

/-!
# Comparing the H expansion with a prescribed array of packed rows

Trmean 190–222. The entire array can share a window bank even when
the motion and terminal entries depend on the lift and marking.
The positions read their cuts using the prescribed window projection.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange.FixedPorts

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds VolumeComparison Puiseux Groups
open Schanuel Presentation Circuit Window FullRows OperandLetters OperandSheets PlacementMean
open scoped Classical

variable {δ : Type} (X Z Y : Reg δ) (P : ℕ) [NeZero P] (m : δ → ℕ) [∀ i, NeZero (m i)]
    (D : Design)
    (A : ∀ l, Fin (D.g l) → Reg δ) (cf : ∀ l j i, GHZ.Config (A l j i))
    (π : ∀ l i, (X.prod (Z.prod Y)) i ≃ ∀ j, A l j i)
    (i : δ) (t ε : ℝ) {h o n d : ℕ} [NeZero n] [NeZero d] (win : Fin h → Fin P)

local notation "pages" => X.prod (Z.prod Y)

variable (x : HExpansion ((issuedBank X Z Y P m D A cf π i t ε).frame win) o n d)
    (H : Fin h → Bool → (Block (issuedBank X Z Y P m D A cf π i t ε).bank.W.gen.portLayout x.L x.K)ˣ)

/-- No identification of different Fintype structures is needed at
the row level. The two fields and all slots stay unchanged. -/
theorem banks_of_packed (rows : Fin h → Packed D x.L x.K)
    (eqn : ∀ a, rows a = pack (window (pages) P m D A cf π i (win a) t ε
      (fun c => (x.leaf a c).leaf.point x.js x.jc n d x.ι x.hζ) (H a))) :
    x.banks H = assemble x.ι x.S x.s x.slot x.wind x.shift rows := by
  rw [funext eqn]
  rfl

/-- After identifying the terminal action, the remaining row
condition is equality of the unprepared point gates, letterwise. -/
theorem banks_of_motion
    (u : Fin h → D.I → (Block (issuedBank X Z Y P m D A cf π i t ε).bank.W.gen.portLayout x.L x.K)ˣ)
    (eqn : ∀ a c, u a c = (x.leaf a c).leaf.point x.js x.jc n d x.ι x.hζ) :
    x.banks H = assemble x.ι x.S x.s x.slot x.wind x.shift
      (fun a => pack (window (pages) P m D A cf π i (win a) t ε (u a) (H a))) := by
  rw [show u = fun a c => (x.leaf a c).leaf.point x.js x.jc n d x.ι x.hζ from
    funext fun a => funext (eqn a)]
  rfl

end
end SectionConjecture.LogBound.PriceChange.FixedPorts
