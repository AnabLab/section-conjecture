import SectionConjecture.LogBound.TerminalFrames.Correction

/-!
# The terminal step over a cloud

Lemma 21.5 (`lem:fixD`). Keep the first code and dyadic
level fixed before varying the Taylor orders. This gives a
constant index set for the sums in both directions.
-/

namespace SectionConjecture.LogBound.TerminalFrames

noncomputable section

open OAI.NumberTheory.Transcendence PadicSchanuel
open Polylogarithm FourierFrames Matrix
open TorusActions TorusCovariance
open LocalWeights LocalWeights.UltrametricAbsoluteValue
open scoped Classical
variable [HasFullValueGroup] {S : Shape} {k : ℕ} {c : S.Code} {i : S.Q}
open Tensor Schanuel Schanuel.Presentation Schanuel.ShiftedLattice Filter
open PadicSchanuel.LatticeGeometry
open OAI.Analysis
open scoped ValuedScan

variable {ι : Type} {L : Reg ι} {W : ValuedEnvironment ι}

/-- Vary orders and label representations at every index,
retaining the same group. -/
structure Sweep (c : S.Code) (i : S.Q) (k : ℕ) (L : Reg ι) where
  first : ι → ℕ+
  second : ι → ℕ+
  root : ι → Correction c i k
  action : ∀ j, GL S.Wire (ZMod (2 ^ k)) →* Equiv.Perm (L j)

namespace Sweep

variable (a : Sweep c i k L)

/-- The two sets of fresh slots act as a passive register. -/
abbrev modes : Reg ι := .mkOf fun j => Fin (a.second j) × Fin (a.first j)

/-- The actual unit at each index in the common ordering. -/
def matrix (j : ι) : GL (L j × a.modes j) ℂ :=
  (a.root j).operator (a.action j) (a.first j) (a.second j)

/-- The group does not depend on j or the number of slots. -/
abbrev index (ι : Type) (c : S.Code) (i : S.Q) (k : ℕ) : Reg ι :=
  Reg.const ι ↥(S.returns c i (ZMod (2 ^ k)))

/-- Invariance of the entire list of quotient partitions for
almost every index. -/
def Compatible (F : Taps.Family W L) : Prop :=
  ∀ᶠ j in W.U, ∀ g : S.returns c i (ZMod (2 ^ k)),
    (F.flag j).Preserves (a.action j g.val)

/-- The fixed group supplies both expansions, with no limit
or growth assumption on the finite representation degree. -/
theorem collects (F : Taps.Family W L) (h : a.Compatible F) :
    F.Decomposes a.modes (fun j => (a.matrix j).val) (index ι c i k) ∧
      F.Decomposes a.modes (fun j => (a.matrix j).inv) (index ι c i k) := by
  have hm : W.Mild (fun j => bits (index ι c i k j)) :=
    W.mild_const (bits ↥(S.returns c i (ZMod (2 ^ k))))
  refine ⟨⟨hm, ?_⟩, ⟨hm, ?_⟩⟩
  · filter_upwards [h] with j hj
    exact ((a.root j).factors (a.action j) (a.first j) (a.second j) (F.flag j) hj).1
  · filter_upwards [h] with j hj
    exact ((a.root j).factors (a.action j) (a.first j) (a.second j) (F.flag j) hj).2

end Sweep

end
end SectionConjecture.LogBound.TerminalFrames
