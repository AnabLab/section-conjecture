import SectionConjecture.LogBound.EndpointFlags.Pair

/-!
# The size of the full register at a window

Sections 16 and 21. Count every Taylor coordinate and the
whole character alphabet. The markings and the routes between
them do not enter the answer.
-/

namespace SectionConjecture.LogBound.FlagReceivers

noncomputable section
open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid ValuedLattice DigitWindows Groups
open scoped Alphabet
open Filter Topology
open Flags DigitBlocks ScalarCopy Ranks Realization

variable {h d : ℕ}

open MarkedWires ShortTranslations
open FlagChanges
open OAI.NumberTheory.Transcendence.PadicSchanuel
variable {K : Region} {Z : Systems} {S : Polylogarithm.Shape}


open PolyAction PolynomialFrames
variable {I : Type} [Fintype I] [DecidableEq I] {d₀ : ℕ}

open Matrix RegisterMatch JointFlags NominatedFrames TorusCovariance
open scoped Classical
attribute [local instance] TorusCovariance.Run.fin TorusCovariance.Run.dec

open TerminalFrames LocalWeights
variable {b : RegisterMatch.Layout Z S I d₀} {i : S.Q} {C : b.shape.Code}
open Tensor Schanuel Schanuel.Presentation Schanuel.ShiftedLattice Filter
open PadicSchanuel.LatticeGeometry
open OAI.Analysis
open scoped ValuedScan


open EndpointFlags
open Polylogarithm TorusActions

variable {L : Type} [Fintype L] [DecidableEq L]
    {N : ℕ} [NeZero N] {s : Polylogarithm.Shape} {x o : Vertex s N}
    (p : GL s.Wire (ZMod N) →* Equiv.Perm L)
    {v : AbsoluteValue ℂ ℝ}

/-- Product of the mode counts along the ordered path. -/
def width : {x : Vertex s N} → Ordered v o x → ℕ
  | _, .start => 1
  | _, .add q _ _ D _ _ _ _ => D * width q

/-- The rank before taking the two terminal corrections. -/
theorem rank (q : Ordered v o x) :
    Fintype.card (q.products p).labels = width q * Fintype.card L := by
  induction q with
  | start => exact (one_mul _).symm
  | add q i c D A B _ _ ih =>
    change Fintype.card (Fin D × (q.products p).labels) =
      D * width q * Fintype.card L
    rw [Fintype.card_prod, Fintype.card_fin, ih, mul_assoc]

/-- Only the length of the page enters the label count. -/
theorem alphabet (J : Type) [Fintype J] [DecidableEq J] :
    Fintype.card (Ambient b J K) =
      Fintype.card (Ambient b (Fin (Fintype.card J)) K) := by
  apply Fintype.card_congr
  exact Equiv.prodCongr
    (Equiv.arrowCongr (Fintype.equivFin J) (Equiv.refl _))
    (Equiv.arrowCongr (Fintype.equivFin J) (Equiv.refl _))

variable [HasFullValueGroup] {ι : Type} (a : Cloud b K C i ι)

/-- Include both terminal Taylor registers, also for H. -/
def modes (k : ι) : ℕ :=
  width (a.data k).steps * ((a.second k : ℕ) * (a.first k : ℕ))

/-- Separate the Taylor multiplicity from the character alphabet.
The page length counts actual positions, including replicas. -/
theorem size (k : ι) :
    Fintype.card (a.labels.prod a.sweep.modes k) = modes a k *
      Fintype.card (Ambient b (Fin (Fintype.card (a.data k).positions.α)) K) := by
  change Fintype.card ((a.data k).run.labels × (Fin (a.second k) × Fin (a.first k))) = _
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  change Fintype.card ((a.data k).steps.products
    (EndpointFlags.act b (a.data k).positions.α K)).labels * _ = _
  rw [rank, modes, mul_right_comm]
  exact congrArg (modes a k * ·) (alphabet (b := b) (K := K) (a.data k).positions.α)

end
end SectionConjecture.LogBound.FlagReceivers
