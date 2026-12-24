import SectionConjecture.LogBound.MarkedWindows.Inputs
import SectionConjecture.LogBound.FlagReceivers.Receive

/-!
# The five local pairs with their arithmetic replacement

Sections 21, 22 and 23.8. One family of marked rows gives the
transport, the anchors, and the first replacement at every test.
The reference is computed before any compiled instruction is
specified, in the register of the corresponding marking.
-/

namespace SectionConjecture.LogBound.MarkedWindows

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
open FlagReceivers Schanuel.Pairing
attribute [local instance] Row.ne EndpointFlags.Paths.group

/-- The anchors and the operand estimates refer to one and the
same atlas. The programs can use different letters at each of
the five tests. -/
theorem receive {N M P : ℕ} [NeZero P] (hn : 0 < N) (e : Equiv.Perm (Fin N))
    (a : Fin M → Row b K (tape b q w r) i h d P (environment β g v s) X)
    (o : Fin N ≃ Fin M × Fin P)
    (hs : ∀ z, ∀ᶠ k in β.U, ((a z).paths k).R = R ∧ ((a z).paths k).s = n ∧
      ((a z).paths k).c.path.root = ((a z).paths k).r.path.root)
    (L : FlagTests.Lease D (JointSampling.prime p) trivial)
    (hv : ∀ᶠ j in β.U, v j ∈ L.good (β.step j) (β.t j))
    {m k T t : ℝ} {l : ℕ} (hm : 0 ≤ m) (hu : 0 ≤ k * T * t)
    (τ : ℕ → ℕ) (ht : ∀ j, β.step j = VolumeComparison.tick (τ j))
    (hc : ∀ j, ∀ᶠ z in β.U, Fintype.card ((a j).run.data z).positions.α =
      pageLen (fun y => (τ y).succ) l z) :
    ∃ (A : Fin N → Flags.Atlas (diagram R n).registers.AB X (2 * (n + 4)))
      (hA : ∀ j, j ≠ .H → ∀ x,
        (population a o x).Tapped j ((A (e x)).ray ((diagram R n).registers.reference j))),
      let G := Position.transport q w r hq hw hi hd hn (diagram R n) e A (population a o) hA
      let δ := window (environment β g v s) (2 * (n + 4)) m (k * T * t) β.step
        (TapDistances.step s (fun z => g.deluge.lift.up (v z)))
      (∀ j x, ((a x).target j δ).val = ValuedCenter.center
        (PhysicalWindows.repeated (a x).m (a x).paths j δ P).rep.lat) ∧
      (∀ j {α : Type} {u w : Term α} (B : ∀ z, (a z).Program u w)
        {ρ σ : ℝ} (hρ : 0 < ρ), Paid a j B δ ρ σ →
          Displays G j (pair a o e j B hn hρ δ) ∧
          (pair a o e j B hn hρ δ).Close (OperandTests.compiled _) σ) ∧
      ∀ j x, dist (G.arc.atlas x).cold (G.arc.reference j x) ^ 2 =
        RaySizes.raw k T t l * RaySizes.energy ((diagram R n).registers.reference j)
          (2 * (n + 4)) := by
  obtain ⟨A, hA, he, hp, hu'⟩ := FlagReceivers.receive g v s R n q w r hq hw hi hd
    hn e (population a o) (fun x => hs (o x).1) L hv hm hu τ ht (fun x => hc (o x).1)
  obtain ⟨hl, templates⟩ := TestedSelection.laws β g v L s hv
  have hl' := TapTemplates.laced (C := system β g v s) (fun _ _ => trivial) hl
  have ref := fun j x => (a x).reference R n (hs x) hl' templates hm hu τ ht (hc x) j
  refine ⟨A, hA, fun j x => (ref j x).realized, ?_, hu'⟩
  intro j α u w B ρ σ hρ hB
  exact ⟨hp j _ (locate a o e j B hn hρ),
    paid a o e j B hn hρ _ (fun _ => rfl) (ref j) (he j) hB⟩

end
end SectionConjecture.LogBound.MarkedWindows
