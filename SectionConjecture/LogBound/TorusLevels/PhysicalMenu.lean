import SectionConjecture.LogBound.TorusLevels.IssuedCells
import SectionConjecture.LogBound.CatalogueLevels.PhysicalOrders

/-!
# Five physical operand tests on one matched cell

Proof-PrescribedRows §§3, 7–9 and trchoice 407–425. Apply the two
price identities from the unpadded positions. Prepare both directions
of the physical test at the common group length. All five tests use
one alternative and therefore one copy numbering on the issued pair.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusLevels

noncomputable section

open SAV Filter OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV SmallDivision Counterexample.Coordinates.Prepared
attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c} {B : Disk l.T ℂ_[p]} {t i : ℕ}

open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open MarkedDraws MarkedCentres PriceRows Scales
attribute [local instance] Packet.ground Packet.tower

open MeasureTheory VolumeComparison ReceiverCost
open scoped EmbeddingLaw
open Marking Vertical AGp.Mark JointPlan PeriodBoxes Sampling
attribute [local instance] Packet.positive probability

variable [NumberField f.π.F] [Algebra f.π.F ℂ]
attribute [local instance] Model.space Model.prob Model.aux Model.markov
open RowLaws PadicSchanuel.LocalWeights VolumeComparison.PriceSelection
attribute [local instance] Observation.space JointPlan.Source.finite
open RowAssembly PriceBounds CostedLists MarkedSelection
open RowExtension ThermalSamples MarkedCatalogue CatalogueLevels
local instance physicalMenuSpaceLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {d : ℕ} {Y : Roof qbar Set.univ}

open RowAssembly.Lists SignedSamples Schanuel Schanuel.Presentation Schanuel.Pairing

namespace PricePlan

variable {U : Opens D} {w : Working U} (g : PricePlan r E B t w)
  (P : Packet r E D B U.W t i w.w.q)

namespace WindowPrograms

open Volume Flags RecoveredTables Prescribed.Strikes
attribute [local instance] finite

variable {g P} {a : g.WindowPrograms P d Y}
  {j N : ℕ} {η : ℝ} [HasFullValueGroup] {pool : Fountain p}
  {cloud : Cloud w.w P d (g.params i P) Y N}
  {s₀ : a.rows.Strikes j η} {hr : a.rows.LossReads pool cloud} {sel : ℕ → ℕ}
  {u : ((augmented cloud (a.rows.series pool)).batch.stage.T.retain sel).experiment.Outcome}
  {j₀ c₀ : ℕ} {hsel : StrictMono sel} {hok : ∀ᶠ l in u.cloud, u.ok j l j₀}
  {hsq : ∀ᶠ l in u.cloud, IsSquare (sel (u.index l) + 1)}
  {hf : ∀ᶠ n in atTop, IsSquare (n + 1) → ∀ hn : a.rows.start j ≤ n,
    ∀ z, Success cloud (a.rows.series pool) j (n := n) z → s₀.Fits hr c₀ n hn}
variable {L : Request (2 * f.π.a) d → a.alts j → ℕ}

open Construction Flags Schanuel.ThermalPrice

local instance physicalMenuSound : Presentation.Sound := Presentation.Sound.holds
local instance physicalMenuLaws : ValuedLatticeLaws :=
  PadicSchanuel.ValuedLatticeTheory.holds.sound

local notation "Req" => Request (2 * f.π.a) d
local notation "A" => Req × LogBound.Test

variable {G₀ : Hubs.Lists p (2 * f.π.a) d u.cloud (u.ok j)}
  {w₀ : ∀ i ν, UnitGrid.Torus p (G₀.dim i ν)}
  {K : ℝ} {z : Construction.Regime}
  {θ : ∀ l, Thermal (tick (sel (u.index l)))}
  {depth : Request (2 * f.π.a) d → LogBound.Test → ℝ}

set_option maxHeartbeats 400000 in
/-- Use a single copy numbering for all tests of the submitted
request. The price pair is given by `packetCounts.matched_prices`.
The two comparisons and the decay estimates use the original length. -/
def matchedTests
    (chart : ThermalSamples.Sample K u.cloud (sel ∘ u.index) θ)
    (W : ∀ c : A, WindowCalendar z K (depth c.1 c.2))
    (alt : Req → a.alts j) (hp : ∀ ν y, 0 < L ν y)
    (hL : ∀ᶠ l in u.cloud, a.len (sel (u.index l)) j = L)
    (φ : a.Matching pool cloud)
    (c : (s₀.matchedMenu hr (a.padded φ) hsel hok hsq hf).Cell)
    (ν : Req) (hy : ∀ b, s₀.alt ν b = alt ν)
    {α β : LogBound.Test → Type} {f₁ f₂ : ∀ b, Term (α b)} {x₁ x₂ : ∀ b, Term (β b)}
    (prices : ∀ b,
      Output.Family.weight (f₁ b) (f₂ b) (chart.priceBoard (W (ν, b)) j).board.P =
        Output.Family.weight (x₁ b) (x₂ b) (chart.priceBoard (W (ν, b)) j).board.P ∧
      (unmatchedCell (a := a) c).W ν b =
        Output.Family.weight (f₁ b) (f₂ b) (chart.priceBoard (W (ν, b)) j).board.P)
    (recv : ∀ b, Fin (L ν (s₀.alt ν b)) →
      Reverse.Local (f₁ b) (f₂ b) ((chart.priceBoard (W (ν, b)) j).count : ℕ))
    (src : ∀ b, Fin (L ν (s₀.alt ν b)) →
      Reverse.Arch (x₁ b) (x₂ b) ((chart.priceBoard (W (ν, b)) j).count : ℕ))
    (direct : ∀ b (q : (s₀.mesh ν b).mesh.Q), Nonempty (ValuedWindow.Rows G₀ j₀ w₀ ν b
      (alignedTrial φ (unmatchedCell (a := a) c) ν b L true q)
      (fun i => (recv b i).forward) (fun i => (src b i).forward)
      ((c.pair ν b).Rp * q) ((c.pair ν b).Rc * q)))
    (inverse : ∀ b (q : (s₀.mesh ν b).mesh.Q), Nonempty (ValuedWindow.Rows G₀ j₀ w₀ ν b
      (alignedTrial φ (unmatchedCell (a := a) c) ν b L false q)
      (fun i => (recv b i).backward) (fun i => (src b i).backward)
      ((c.pair ν b).Rp * q) ((c.pair ν b).Rc * q)))
    (tailP : ∀ b, ∃ i, ∀ k, WireDecay.Covered (s₀.tails ν b i)
      (c.pair ν b).Rp (recv b k).forward)
    (tailC : ∀ b, ∃ i, ∀ k, ArchDecay.Covered (s₀.tails ν b i)
      (c.pair ν b).Rc (src b k).forward) :
    ∀ b, OperandTests.Physical
      (copiesAt (a := a) (unmatchedCell (a := a) c)
        hp hL ν (alt ν)) (c.pair ν b) G₀ w₀ ν := by
  intro b
  let e := unmatchedCell (a := a) c
  have h := prices b
  have hpos := (units (P.two w.w) 0 j).R_pos
  exact physicalAt (G₀ := G₀) (w₀ := w₀) φ e hp hL ν b (hy b)
    (physicalTest φ e hp hL ν b (recv b) (src b) hpos hpos h.1 h.2
      (direct b) (inverse b) (tailP b) (tailC b))

end WindowPrograms
end PricePlan
end
end SectionConjecture.LogBound.TorusLevels
