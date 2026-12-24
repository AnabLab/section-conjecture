import SectionConjecture.LogBound.TapWindows.Labels

/-!
# The scanned repeated reference on a marked register

Section 22 after Lemma 22.1. Compare the actual two lattice
values. The frequency coordinate is invisible away from zero,
and all quotient tests refer to the same labels before and
after the scan.
-/

namespace SectionConjecture.LogBound.TapWindows

noncomputable section
open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation
open PadicSchanuel.LocalWeights PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
open PadicSchanuel.LatticeGeometry
open OAI.Analysis
open Matrix Filter Schanuel.ShiftedLattice
open scoped Classical Kronecker ValuedScan
open Schanuel.Window WireTensor
open ValuedScan (cutAt scan)

variable [HasFullValueGroup] {ι : Type} {W : ValuedEnvironment ι}
    {R S X : Reg ι} {d : Bulk ι}


open TapTemplates Taps PeriodBounds Schanuel.Circuit SmallSpaces
variable [OperatorBounds] {β : ChargeScale ι}
    (a : ι → Side) (p : ∀ i, NonarchimedeanPrice ℂ (β.t i))
    {P : ℕ} [NeZero P] (m : ι → ℕ) [∀ j, NeZero (m j)]
    {Y Z : Reg ι}

local notation "V" => β.envₚ a p

/-- An arbitrary number of selected frequencies can be retained.
The restriction on the sites concerns the flag alone. -/
theorem match_scan (F : Family V X) (G : Family V R)
    (e : ∀ i, (R.prod Y) i ≃ ((rack m).prod (X.prod Z)) i)
    (hf : ∀ i, (F.flag i).base = 0) (hg : ∀ i, (G.flag i).base = 0)
    (he : ∀ i t (x y : ((rack m).prod (X.prod Z)) i),
      tests (F.flag i) t x.2.1 y.2.1 ↔
        tests (G.flag i) t ((e i).symm x).1 ((e i).symm y).1)
    (x : ValuedOriginComponent V (R.prod Y))
    (hx : x.val = ValuedCenter.center (G.tapped Y).lat)
    (y : ValuedOriginComponent V ((belt P m).prod (X.prod Z)))
    (hy : y.val = ValuedCenter.center (array (belt P m) (point F Z)).rep.lat) (j : Fin P) :
    reindex a p _ _ e x = scan j y := by
  apply Component.ext
  rw [measured e a p (labels hg) (repeated e hf he) x hx, reference _ j m y hy]

end
end SectionConjecture.LogBound.TapWindows
