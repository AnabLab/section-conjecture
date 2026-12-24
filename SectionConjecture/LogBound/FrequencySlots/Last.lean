import SectionConjecture.LogBound.FrequencySlots.Taylor
import SectionConjecture.LogBound.TerminalFrames.Correction

/-!
# The two final Taylor gates on a retained frequency register

Lemma 21.5 (`lem:fixD`) and Appendix B. Cancel the change of
marking at the intermediate vertex. Apply the frame identity
on every retained frequency, then restore the register order
of the taps.
-/

namespace SectionConjecture.LogBound.FrequencySlots

noncomputable section
open Matrix Equiv OAI.NumberTheory.Transcendence PadicSchanuel
open Polylogarithm FourierFrames TorusActions TorusCovariance
open LocalWeights LocalWeights.UltrametricAbsoluteValue
open TerminalFrames
open scoped Kronecker Classical

variable [HasFullValueGroup] {S : Shape} {k : ℕ}
    {L : Type} [Fintype L] [DecidableEq L]
    (p : GL S.Wire (ZMod (2 ^ k)) →* Perm L)
    {c : S.Code} {i : S.Q} (a : Correction c i k) (m D E : ℕ)

/-- Use the reference route after cancellation at the middle
marking. The second block of Taylor slots is still present. -/
theorem operator_eq :
    (a.operator p D E).val =
      slots D E ((1 : Matrix (Fin E) (Fin E) ℂ) ⊗ₖ
        (a.reference.basic p ν c D).val) := by
  have hv : Radicals.Tame (2 ^ k) ν :=
    Or.inr ⟨ultrametric, IntegralFrames.tame k a.odd⟩
  rw [Correction.operator, TerminalFrames.cancel p _ _ _ _ _ _ _ _ hv a.left a.right a.last]
  rfl

/-- The whole terminal operator commutes with selecting the
frequency block, even on a point which is not a product. -/
theorem operator :
    Blocks (Equiv.prodAssoc (Fin m) L (Fin E × Fin D))
      (a.operator (TorusCovariance.extend p m) D E).val (a.operator p D E).val := by
  have ht : Blocks (Blocks.step (Equiv.refl (Fin m × L)) D)
      (a.reference.basic (TorusCovariance.extend p m) ν c D).val
      (a.reference.basic p ν c D).val := by
    unfold Route.basic Vertex.leg
    exact transport (fun _ _ _ => rfl) D
      (IsPrimitiveRoot.coe_units_iff.mpr a.reference.left.primitive) _ _
  rw [operator_eq, operator_eq]
  rintro r s ⟨x,j,l⟩ ⟨y,j',l'⟩
  exact ht.tensor (1 : Matrix (Fin E) (Fin E) ℂ) r s (j,l,x) (j',l',y)

end
end SectionConjecture.LogBound.FrequencySlots
