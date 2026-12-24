import SectionConjecture.LogBound.ArcCharts.Bundle
import SectionConjecture.LogBound.TestedSelection.Charge

/-!
# Simultaneous readings on the sampled finite-place price

Sections 16 and 19. Use the price lift of the finite-place
rows, including its actual charge. The five readings share the
same arm of the experiment, day subsequence and list of positions.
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


open EndpointFlags ArcCharts
open Schanuel.Circuit FlagTests TapCoordinates
open PeriodBounds.ExactCosts VolumeComparison Arith
open scoped EmbeddingLaw
open TestedSelection

local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {p : ℕ} [Fact p.Prime] {D : Roof qbar Set.univ}
    {β : ChargeScale ℕ} (g : PriceSelection.Fountain p)
    (v : ∀ j, Warm (JointSampling.prime p) (β.t j)) (s : ℕ → Side)
    {X : Type} [MetricSpace X] (R : Ingress Z K h d) (n : ℕ)

/-- One atlas on the whole finite sample. At the enumerated
arc index e j we use the transported position at index j, also
when measuring H. -/
theorem sampled {N : ℕ} (e : Equiv.Perm (Fin N))
    (a : Fin N → Position b K C i h d (environment β g v s) X)
    (hs : ∀ j, Split s (fun z => g.deluge.lift.up (v z)) (a j) R n)
    (L : FlagTests.Lease D (JointSampling.prime p) trivial)
    (hv : ∀ᶠ j in β.U, v j ∈ L.good (β.step j) (β.t j))
    {m k T t : ℝ} {l : ℕ} (hm : 0 ≤ m) (hu : 0 ≤ k * T * t)
    (τ : ℕ → ℕ) (ht : ∀ j, β.step j = VolumeComparison.tick (τ j))
    (hc : ∀ j, ∀ᶠ z in β.U, Fintype.card ((a j).run.data z).positions.α =
      pageLen (fun y => (τ y).succ) l z) :
    ∃ A : Fin N → Flags.Atlas (diagram R n).registers.AB X (2 * (n + 4)),
      (∀ j x, (a x).At j ((A (e x)).ray ((diagram R n).registers.reference j))
        (window (environment β g v s) (2 * (n + 4)) m (k * T * t) β.step
          (TapDistances.step s (fun z => g.deluge.lift.up (v z)))) 0) ∧
      ∀ j x, dist (A x).cold ((A x).ray ((diagram R n).registers.reference j)) ^ 2 =
        RaySizes.raw k T t l * RaySizes.energy ((diagram R n).registers.reference j)
          (2 * (n + 4)) := by
  obtain ⟨hl, w⟩ := TestedSelection.laws β g v L s hv
  have hl' := TapTemplates.laced (C := system β g v s) (fun _ _ => trivial) hl
  have single (j : Fin N) := bundle s _ (a j) R n (hs j) hl' w hm hu
    (rate s _ (a j) τ l ht (hc j))
  choose A hA dA using single
  refine ⟨A ∘ e.symm, fun j x => ?_, fun j x => dA (e.symm x) j⟩
  rw [Function.comp_apply, e.symm_apply_apply]
  exact hA x j

end
end SectionConjecture.LogBound.FlagReceivers
