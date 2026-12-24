import SectionConjecture.LogBound.FlagReceivers.Size
import SectionConjecture.LogBound.SmallSpaces.Reindex
import SectionConjecture.LogBound.TestedSelection.Charge

/-!
# One place for all the windows

Sections 15–16. Use the price of the retained charge.
The words on the two sides may have different names, initial
markings, divisibility profiles and lengths. Only the products
of the Taylor mode counts, including the last two, must agree.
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
variable [HasFullValueGroup]
    {b : RegisterMatch.Layout Z S I d₀} {i : S.Q} {C : b.shape.Code}
open Tensor Schanuel Schanuel.Presentation Schanuel.ShiftedLattice Filter
open PadicSchanuel.LatticeGeometry
open OAI.Analysis
open scoped ValuedScan


open EndpointFlags TestedSelection
open PeriodBounds.ExactCosts VolumeComparison Arith
open scoped EmbeddingLaw

local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {p : ℕ} [Fact p.Prime] {β : ChargeScale ℕ} (g : PriceSelection.Fountain p)
    (v : ∀ j, Warm (JointSampling.prime p) (β.t j)) (s : ℕ → Side)

/-- The spaces of the positions of the receiver array. -/
theorem places {N : ℕ} (hn : 0 < N) (a : Fin N → Cloud b K C i ℕ)
    {M L : ℕ → ℕ} (hm : ∀ j k, modes (a j) k = M k)
    (hl : ∀ j k, Fintype.card ((a j).data k).positions.α = L k) :
    ∃ (X : Type) (_ : MetricSpace X),
      CAT.Space X ∧ Nonempty (∀ j, (a j).space (environment β g v s) ≃ᵢ X) := by
  have : Nonempty (Fin N) := ⟨⟨0, hn⟩⟩
  apply SmallSpaces.common (b := β) s (fun t => g.deluge.lift.up (v t))
    (fun j => (a j).labels.prod (a j).sweep.modes)
  intro j z k
  rw [size, size, hm, hm, hl, hl]

end
end SectionConjecture.LogBound.FlagReceivers
