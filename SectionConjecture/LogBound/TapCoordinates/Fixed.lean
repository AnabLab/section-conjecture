import SectionConjecture.LogBound.TapChanges.Family

/-!
# Zero cost with unchanged hub coordinates

Section 21 (`lem:fixD`). If only the names at the tapped
ports change, the unshifted lattices themselves coincide.
-/

namespace SectionConjecture.LogBound.TapCoordinates

noncomputable section
open Matrix
open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation
open PadicSchanuel.LocalWeights PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
open PadicSchanuel.LatticeGeometry
open OAI.Analysis
open Schanuel.ShiftedLattice Filter
open scoped Classical Kronecker ValuedScan
open Taps


variable [HasFullValueGroup] {ι : Type} {W : ValuedEnvironment ι}
    {R S : Reg ι} {F G : Family W R} {g : ∀ i, Equiv.Perm (R i)}

open TapChanges


/-- Arbitrary changes of names at the taps with unchanged inputs. -/
theorem identical [ValuedLatticeLaws]
    (h : Along F G (fun i => Equiv.refl (R i))) (S : Reg ι) :
    (F.tapped S).lat = (G.tapped S).lat := by
  have hm : (move W S (fun i => Equiv.refl (R i))).mat = 1 := by
    funext i
    exact Equiv.pmat_refl
  simpa only [hm, ValuedLattice.push_one] using h.push S

end
end SectionConjecture.LogBound.TapCoordinates
