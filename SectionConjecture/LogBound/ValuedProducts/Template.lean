import SectionConjecture.LogBound.ValuedProducts.Uniform
import SectionConjecture.LogBound.WireScan.Product

/-!
# The template tree at the receiver

Addendum, Lemma 22.1 (W1)–(W4), at the finite place. A gate of the price system with the
same matrices as a valued gate acts on the marked points as that gate does. So a placement
gate that is a port permutation acts on the points as the valued permutation gate. Substitute
the placement program into a tree of leaf gates. The leaf `(c, i)` applies the valued
permutation of the placement gate `i` and then the leaf gate `U c`. Its value at the common
product `both a (2t-a) n` behind the belt is within the placement error of the tree evaluated
at the gated copies of the template of width `a ≤ t`, with the belt and the padding at the
origin.
-/

namespace SectionConjecture.LogBound.ValuedProducts

noncomputable section

open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation
open PadicSchanuel.LocalWeights PadicSchanuel.LatticeGeometry Schanuel.ShiftedLattice
open OAI.Analysis Filter
open scoped Classical ValuedScan
open PeriodBounds Schanuel.Circuit FlagTests
open ValuedReading ValuedCenter PlacementMean
open Schanuel.Window (belt)

variable [OperatorBounds] [HasFullValueGroup] {ι : Type} {b : ChargeScale ι}
    {k : DenseValueField} (s : ι → Side) (p : ∀ i, NonarchimedeanPrice ℂ (b.t i))
    {X Y : Safe (b.frost k)}

local notation "C₀" => PriceSystem.frost b k s p
local notation "W₀" => b.envₚ s p

/-- A gate of the price system acts on the marked points as any valued gate with the same
matrices. -/
theorem point_run (g : Y ⇝ Y) (D : ValuedAction.Gate W₀ Y.toReg) (h : ∀ i, D.mat i = g.mat i)
    (x : Hall C₀ Y) : (run g x).point = D.act x.point := by
  refine Component.ext ((Hall.val_run g x).trans ?_)
  show AmbientLattice.push (x.val.rescale _) _ g.twist.mat g.twist.surj =
    AmbientLattice.push x.val _ D.mat D.onto
  rw [AmbientLattice.rescale_self]
  congr 1
  exact (funext h).symm

/-- Bridge for port permutations: the price-system permutation gate acts on the marked points
as the valued permutation gate. -/
theorem point_run_perm (f : ∀ i, Equiv.Perm (Y i)) (x : Hall C₀ Y) :
    (run (AdmissibleGate.perm f : Y ⇝ Y) x).point =
      (ValuedAction.Gate.perm W₀ Y.toReg f).act x.point :=
  point_run s p _ _ (fun _ => rfl) x

/-- A permutation on the second factor of a pair acts as the valued permutation gate repeated
on the passive first factor. -/
theorem point_run_passive (f : ∀ i, Equiv.Perm (Y i)) (x : Hall C₀ (X ◇ Y)) :
    (run (idG ⨷ (AdmissibleGate.perm f : Y ⇝ Y)) x).point =
      ((ValuedAction.Gate.perm W₀ Y.toReg f).passive X.toReg).act x.point :=
  point_run s p _ _ (fun _ => rfl) x

end
end SectionConjecture.LogBound.ValuedProducts
