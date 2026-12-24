import SectionConjecture.LogBound.MarkedWindows.Row
import SectionConjecture.LogBound.FlagReceivers.Sampled

/-!
# The full reference from the split chart

Section 21 before Lemma 21.5 and the repeated reference in
Lemma 22.1. Run the same geometric chart argument with the
full frequency register. No individual window is used to infer
a uniform distance bound for the full array.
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

open Schanuel.Circuit ValuedAction
open ValuedScan (scan)
open PhysicalWindows
open Schanuel.Pairing

variable [OperatorBounds] {ι : Type} {β : ChargeScale ι} {s : ι → Side}
    {p : ∀ j, NonarchimedeanPrice ℂ (β.t j)}
    {X : Type} [PseudoMetricSpace X] {P : ℕ} [NeZero P]

local notation "W" => β.envₚ s p

open FlagReceivers ArcCharts TapCoordinates
open Schanuel.Circuit FlagTests
open PeriodBounds.ExactCosts VolumeComparison Arith
open scoped EmbeddingLaw

namespace Row
attribute [local instance] ne
variable (a : Row b K C i h d P (β.envₚ s p) X)


/-- Length of the whole register prior to the scan. -/
abbrev width (t : ι) := P * a.m t

/-- Keep the frequency on the full array, including all windows. -/
abbrev expanded := family a.run a.width

variable {Y : Type} [MetricSpace Y]

/-- The same paired marks read on the unsplit register. -/
def whole (e : a.expanded.space W ≃ᵢ Y) : Position b K C i h d W Y where
  run := a.expanded
  paths := PhysicalWindows.paths a.width a.paths
  cost := PhysicalWindows.fits a.width a.cost
  place := e
  seed := (PhysicalWindows.place a.run a.width s p).symm a.seed

/-- A measured reference in this chart gives a genuine full
input in the origin component, with its canonical shift. -/
theorem full_of_chart (e : a.expanded.space W ≃ᵢ Y) (j : Test)
    (δ : EndpointFlags.Profile W) (hδ : ∀ t, (δ.schedule t).base = 0)
    (z : Y) (hz : (a.whole e).At j z δ 0) :
    TapPrices.Here (repeated a.m a.paths j δ P).rep := by
  have ht := (recover (a.whole e) j δ hz).1
  let g := PhysicalWindows.flag a.paths j δ
  let f := PhysicalWindows.flag (PhysicalWindows.paths a.width a.paths) j δ
  have hm : (PhysicalWindows.place a.run a.width s p
      (TapPrices.realize (tap (a.whole e) j δ))).val =
      ValuedCenter.center (repeated a.m a.paths j δ P).rep.lat :=
    TapWindows.measured (PhysicalWindows.order a.run a.width) s p
      (TapWindows.labels (F := f) (PhysicalWindows.base _ j δ hδ))
      (TapWindows.repeated (F := g) _ (PhysicalWindows.base _ j δ hδ)
        (PhysicalWindows.levels a.width a.paths j δ)) _ ht.realized
  unfold TapPrices.Here
  rw [← hm]
  exact Component.same _

attribute [local instance] Paths.group

/-- Existence of the required centered full reference, derived
from the same split chart and the same page count. In particular
it is independent of the marking-to-window enumeration. -/
theorem reference {F : DenseValueField} (R : Ingress Z K h d) (n : ℕ)
    (hs : ∀ᶠ k in β.U, (a.paths k).R = R ∧ (a.paths k).s = n ∧
      (a.paths k).c.path.root = (a.paths k).r.path.root)
    (hl : Laced (PriceSystem.frost β F s p))
    (w : FlagTemplateLaws (PriceSystem.frost β F s p))
    {m k T t : ℝ} {l : ℕ} (hm : 0 ≤ m) (hu : 0 ≤ k * T * t)
    (τ : ι → ℕ) (ht : ∀ i, β.step i = VolumeComparison.tick (τ i))
    (hc : ∀ᶠ i in β.U, Fintype.card (a.run.data i).positions.α =
      pageLen (fun j => (τ j).succ) l i) (j : Test) :
    TapPrices.Here (repeated a.m a.paths j
      (window W (2 * (n + 4)) m (k * T * t) β.step (TapDistances.step s p)) P).rep := by
  obtain ⟨Y, met, _, ⟨e⟩⟩ := SmallSpaces.model W (active a.expanded)
  have hs' : Split s p (a.whole e) R n := hs
  obtain ⟨D, hd, _⟩ := ArcCharts.bundle s p (a.whole e) R n hs' hl w hm hu
    (ArcCharts.rate s p (a.whole e) τ l ht hc)
  exact a.full_of_chart e j _ (fun _ => rfl) _ (hd j)

end Row

end
end SectionConjecture.LogBound.MarkedWindows
