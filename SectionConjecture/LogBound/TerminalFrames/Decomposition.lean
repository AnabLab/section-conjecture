import SectionConjecture.LogBound.TerminalFrames.Unit
import SectionConjecture.LogBound.Taps.Family

/-!
# The decomposition used in the permutation criterion

Lemma 21.4 (`lem:permfix`). An expansion in the integral
group algebra gives the two tapped decompositions, as soon
as each return acts on the partitions. The group and its
representations are the original ones.
-/

namespace SectionConjecture.LogBound.TerminalFrames

noncomputable section

open OAI.LinearAlgebra.Matrix (permuteJets)
open OAI.Analysis.Fourier OAI.NumberTheory.Transcendence.PadicSchanuel
open Polylogarithm FourierFrames Matrix
open TorusActions TorusCovariance

variable {S : Shape} {k : ℕ}
    {L : Type} [Fintype L] [DecidableEq L]
    (p : GL S.Wire (ZMod (2 ^ k)) →* Equiv.Perm L)
    {x z : S.Q → ℂˣ} {i : S.Q}
    (c : S.Code) (D : ℕ)
open LocalWeights LocalWeights.UltrametricAbsoluteValue
open LocalTaylor IntegralFrames
open scoped Classical
variable [HasFullValueGroup] (c' : S.Code) (E : ℕ)
  (A A' : Route (2 ^ k) i x z) (B : Route (2 ^ k) i z z)
  (b : Endpoint (2 ^ k) z)

open Taps

/-- Collect for any common tap system respecting the returns
of the first code. This system can have any finite depth. -/
theorem decomposes (h₂ : ν (2 : ℂ) = 1) (hx : Small ν c i x)
    (hz : Small ν c i z) (hz' : Small ν c' i z)
    (ha : (x i).val = 2) (hb : (z i).val = 1)
    (F : Taps.Flag L) (hF : ∀ g : S.returns c i (ZMod (2 ^ k)), F.Preserves (p g.val)) :
    let g := unit (pair p c D c' E A A' B b ν)
    F.Decomposition g.val (S.returns c i (ZMod (2 ^ k))) ∧
      F.Decomposition g.inv (S.returns c i (ZMod (2 ^ k))) := by
  have key {H : Matrix (L × Fin E × Fin D) (L × Fin E × Fin D) ℂ}
      (h : Collected (IntegralFrames.action p c i) H) :
      F.Decomposition H (S.returns c i (ZMod (2 ^ k))) := by
    obtain ⟨W, hW, hw⟩ := h
    exact ⟨IntegralFrames.action p c i, W, hW, hF, hw⟩
  obtain ⟨f, r⟩ := expansion p c D c' E A A' B b h₂ hx hz hz' ha hb
  exact ⟨key f, key r⟩

end
end SectionConjecture.LogBound.TerminalFrames
