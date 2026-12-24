import SectionConjecture.LogBound.TerminalFrames.Decomposition

/-!
# The terminal correction at a finite index

Section 18 and Lemma 21.5. Record the endpoints and the two
actual codes separately from the permutation representation
and jet orders. Keep all auxiliary markings.
-/

namespace SectionConjecture.LogBound.TerminalFrames

noncomputable section

open OAI.NumberTheory.Transcendence PadicSchanuel
open Polylogarithm FourierFrames Matrix
open TorusActions TorusCovariance
open LocalWeights LocalWeights.UltrametricAbsoluteValue
open scoped Classical
variable [HasFullValueGroup] {S : Shape} {k : ℕ} {c : S.Code} {i : S.Q}

/-- Two terminal scalar steps at the transported valuation. -/
structure Correction (c : S.Code) (i : S.Q) (k : ℕ) where
  start : S.Q → ℂˣ
  stop : S.Q → ℂˣ
  second : S.Code
  reference : Route (2 ^ k) i start stop
  firstRoute : Route (2 ^ k) i start stop
  secondRoute : Route (2 ^ k) i stop stop
  middle : Endpoint (2 ^ k) stop
  odd : ν (2 : ℂ) = 1
  left : Small ν c i start
  right : Small ν c i stop
  last : Small ν second i stop
  two : (start i).val = 2
  one : (stop i).val = 1

namespace Correction
variable (a : Correction c i k) {L : Type} [Fintype L] [DecidableEq L]
  (p : GL S.Wire (ZMod (2 ^ k)) →* Equiv.Perm L) (D E : ℕ)

/-- The composed unit in the order of the tapped presentation. -/
def operator : GL (L × Fin E × Fin D) ℂ :=
  unit (pair p c D a.second E a.reference a.firstRoute a.secondRoute a.middle ν)

/-- The expansion witnesses use a single fixed index type. -/
theorem factors (F : Taps.Flag L)
    (hF : ∀ g : S.returns c i (ZMod (2 ^ k)), F.Preserves (p g.val)) :
    F.Decomposition (a.operator p D E).val (S.returns c i (ZMod (2 ^ k))) ∧
      F.Decomposition (a.operator p D E).inv (S.returns c i (ZMod (2 ^ k))) :=
  decomposes p c D a.second E a.reference a.firstRoute a.secondRoute a.middle
    a.odd a.left a.right a.last a.two a.one F hF

end Correction

end
end SectionConjecture.LogBound.TerminalFrames
