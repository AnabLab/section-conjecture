import SectionConjecture.LogBound.PhysicalWindows.Cloud
import SectionConjecture.LogBound.WindowReindex.Tail

/-!
# Ordered scalar products on the present

Lemmas 21.4 and 21.5. Transport both ordered products on
the entire origin component to passive extensions in the
order used by the frequency contraction.
-/

namespace SectionConjecture.LogBound.PhysicalWindows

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
variable {K : Region} {Z : Systems} {S : Polylogarithm.Shape} {A : Type} [AddCommGroup A]
    {Y : A} {y : S.Q → ℂˣ}

open PolyAction PolynomialFrames
variable {I : Type} [Fintype I] [DecidableEq I] {d₀ : ℕ}

open Matrix RegisterMatch JointFlags NominatedFrames TorusCovariance
open scoped Classical
attribute [local instance] TorusCovariance.Run.fin TorusCovariance.Run.dec

open TerminalFrames LocalWeights
variable [HasFullValueGroup]
    {b : RegisterMatch.Layout Z S I d₀} {i : S.Q} {C : b.shape.Code}

open EndpointFlags
open TorusActions FourierFrames OrderedBounds
open scoped Kronecker

open Tensor Schanuel Schanuel.Presentation Schanuel.ShiftedLattice
open PadicSchanuel.LatticeGeometry
open OAI.Analysis
open scoped ValuedScan
open Schanuel.Window (belt rack)
open FrequencySlots

variable {ι : Type} (a : Cloud b K C i ι) (m : ι → ℕ)
    [∀ j, NeZero (m j)]

open Schanuel.Circuit SmallSpaces
variable [OperatorBounds] {β : ChargeScale ι} (s : ι → Side)
    (p : ∀ j, NonarchimedeanPrice ℂ (β.t j))

local notation "W" => β.envₚ s p

/-- Old labels together with the two final Taylor slots. -/
abbrev active := a.labels.prod a.sweep.modes

/-- Place the frequency register first, on this very same ray
and side at the finite place. -/
def place : (family a m).space W ≃ᵢ ValuedOriginComponent W ((rack m).prod (active a)) :=
  reindex s p _ _ (order a m)

variable {a s p} (hc : OrderedBounds.Fits (β.envₚ s p) a.cost)

omit [OperatorBounds] in
include hc in
/-- The original scaled bound suffices after marking. -/
theorem fits : OrderedBounds.Fits W (family a m).cost := by
  rw [cost]
  exact hc

/-- The common point at every marked position. -/
theorem common (z : (family a m).space W) :
    place a m s p (Cloud.commonPoint (fits m hc) z) =
      ((Cloud.commonGate hc).passive (rack m)).act (place a m s p z) := by
  refine WindowReindex.passive s p (rack m) (order a m) (Cloud.commonGate (fits m hc))
    (Cloud.commonGate hc) ?_ z
  refine .of_forall fun j => ?_
  change Blocks (order a m j)
    (((marked (a.data j) ⟨m j, NeZero.pos _⟩).run.common).val ⊗ₖ
      (1 : Matrix (a.sweep.modes j) (a.sweep.modes j) ℂ))
    ((a.data j).run.common.val ⊗ₖ (1 : Matrix (a.sweep.modes j) (a.sweep.modes j) ℂ))
  erw [FrequencySlots.common_eq (a.data j) ⟨m j, NeZero.pos _⟩]
  exact WindowReindex.tail (F := Fin (m j)) (N := a.sweep.modes j) (a.data j).run.common.val

/-- The pre-correction arc product at every marked position. -/
theorem arc (z : (family a m).space W) :
    place a m s p ((Cloud.arcGate (fits m hc)).act z) =
      ((Cloud.arcGate hc).passive (rack m)).act (place a m s p z) := by
  refine WindowReindex.passive s p (rack m) (order a m) (Cloud.arcGate (fits m hc))
    (Cloud.arcGate hc) ?_ z
  refine .of_forall fun j => ?_
  change Blocks (order a m j)
    (((marked (a.data j) ⟨m j, NeZero.pos _⟩).run.arc).val ⊗ₖ
      (1 : Matrix (a.sweep.modes j) (a.sweep.modes j) ℂ))
    ((a.data j).run.arc.val ⊗ₖ (1 : Matrix (a.sweep.modes j) (a.sweep.modes j) ℂ))
  erw [FrequencySlots.arc_eq (a.data j) ⟨m j, NeZero.pos _⟩]
  exact WindowReindex.tail (F := Fin (m j)) (N := a.sweep.modes j) (a.data j).run.arc.val

end
end SectionConjecture.LogBound.PhysicalWindows
