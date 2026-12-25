import SectionConjecture.LogBound.FlagReceivers.Sampled
import SectionConjecture.LogBound.FlagReceivers.Pair
import SectionConjecture.LogBound.EndpointFlags.Receiver

/-!
# Reading all five pairs at the sampled places

Sections 16, 21.7 and 23.8. The same marked family furnishes both
inputs of the finite-place part of SignalReadings.packet. This is
before approximation by the charged programs, so it applies with
any isometric naming of the finite registers.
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

open Polylogarithm FinalReturns
open Volume SignalReadings
attribute [local instance] Operands.lattice Operands.book Operands.metric Operands.priced

local instance : Finite (diagram R n).registers.AB := inferInstanceAs (Finite (Register Z K))

variable (q : S.O → S.S → MonomialWeights S.Q)
    (w : S.O → I → MonomialWeights S.Q) (r : Z.inputs.α → MonomialWeights S.Q)
    (hq : ∀ o z, Independent i (q o z)) (hw : ∀ o z, Independent i (w o z))
    (hi : ∀ z, S.sel z ≠ i) (hd : S.D - 1 ≤ d₀)

/-- One transport for every test, including the endpoint at H,
and every receiving program on the specified registers. -/
theorem receive {N : ℕ} (hn : 0 < N) (e : Equiv.Perm (Fin N))
    (a : Fin N → Position b K (tape b q w r) i h d (environment β g v s) X)
    (hs : ∀ j, Split s (fun z => g.deluge.lift.up (v z)) (a j) R n)
    (L : FlagTests.Lease D (JointSampling.prime p) trivial)
    (hv : ∀ᶠ j in β.U, v j ∈ L.good (β.step j) (β.t j))
    {m k T t : ℝ} {l : ℕ} (hm : 0 ≤ m) (hu : 0 ≤ k * T * t)
    (τ : ℕ → ℕ) (ht : ∀ j, β.step j = VolumeComparison.tick (τ j))
    (hc : ∀ j, ∀ᶠ z in β.U, Fintype.card ((a j).run.data z).positions.α =
      pageLen (fun y => (τ y).succ) l z) :
    ∃ (A : Fin N → Flags.Atlas (diagram R n).registers.AB X (2 * (n + 4)))
      (ht : ∀ j, j ≠ .H → ∀ x,
        (a x).Tapped j ((A (e x)).ray ((diagram R n).registers.reference j))),
      let G := Position.transport q w r hq hw hi hd hn (diagram R n) e A a ht
      let δ := window (environment β g v s) (2 * (n + 4)) m (k * T * t) β.step
        (TapDistances.step s (fun z => g.deluge.lift.up (v z)))
      (∀ j k, TapPrices.Here (tap (a k) j δ)) ∧
      (∀ j (P : Operands.{1} N)
        (f : ∀ x, (a (slot e j x)).run.space (environment β g v s) ≃ᵢ P.X x),
        Displays G j (pair e a δ j P f)) ∧
      ∀ j x, dist (G.arc.atlas x).cold (G.arc.reference j x) ^ 2 =
        RaySizes.raw k T t l * RaySizes.energy ((diagram R n).registers.reference j)
          (2 * (n + 4)) := by
  obtain ⟨A, hA, hD⟩ := sampled g v s R n e a hs L hv hm hu τ ht hc
  refine ⟨A, fun j _ x => ⟨_, 0, hA j x⟩,
    fun j k => (recover _ j _ (hA j k)).1, ?_, hD⟩
  intro j P f
  have hr := located e a _ j P f (fun z => (A z).ray ((diagram R n).registers.reference j)) (hA j)
  by_cases hj : j = .H
  · subst j
    exact hr
  · unfold Displays
    rw [ite_eq_right hj] at hr ⊢
    exact hr

end
end SectionConjecture.LogBound.FlagReceivers
