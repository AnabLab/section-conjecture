import SectionConjecture.LogBound.TorusLevels.IssuedCells
import SectionConjecture.LogBound.TorusLevels.StageDepth
import SectionConjecture.LogBound.SeedEstimates.CentralSeats

/-!
# Clip and depth before the two arithmetic lists

Trwindow 34–49 and 162–207, trperiod 1176–1183 and Proof-NativePanel
§§3–4. Fix one rate for lifting the scale filter, seat the finite source
formats, then choose the seed budgets, strip and inner depth in order.
The gates and both matching rules can still depend on that regime.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusLevels

noncomputable section

open SAV Filter Topology OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV SmallDivision Vertical Division Complexity Equations JetHeight
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open Projection.Geometry
attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
  [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {σ ρ : Type} {u : σ → l.T.R} {z : ρ → l.T.R} {T : Tower l.sectionAtZero u}
  {α : Rate T.forms} {K : IntermediateField ℚ k} {e : ℕ}
  {A : MarkedJets.Preparation T z} {H : D.ListOnOpen z A.rate A.field A.exponent}
  {B : Disk l.T ℂ_[p]} {W : Set (D.S → ℂ_[p])} {t i : ℕ}
  {q : ℕ}

open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open MarkedDraws
attribute [local instance] Packet.ground Packet.tower

open MarkedCentres PriceRows Scales TorusCharts
attribute [local instance] Minors.field Minors.number Minors.finite

variable {τ : Type} {V : TorusCharts.Values l.T τ} {F : V.Presentation u}
  {L : RationalRows.ListBound H (F.slots ρ f.π.a)} {hv : V.Fits B}
  [Finite σ] [Finite ρ] [Finite τ]
attribute [local instance] TorusSamples.finite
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
local instance uniformDepthsLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {d : ℕ} {Y : Roof qbar Set.univ}

open MarkedAgreement MarkedTransfer MarkedLimits
open RowAssembly.Lists

variable {place : Reverse.Place p} {pair : Pair p Y}
  {he : A.rate.exponent + A.exponent ≤ C₁}

open Construction ProductDisks PassiveWindows
open OAI.AlgebraicGeometry.ZilberPink.Nonstandard

local instance uniformDepthsDigit : Digit := ⟨2, Nat.prime_two⟩
local instance uniformDepthsArena : Arena.Facts := Arena.Facts.holds

variable {O : ℕ → Opens D} {w : ∀ j, Working (O j)}

namespace PhysicalPrograms

open OAI.AlgebraicGeometry.ZilberPink
open SeedEstimates HodgeBounds

variable {S : MarkedWires.Shape} {width δ : ℝ} {R₀ t₀ : ℕ} {ha : r.Affine}

/-- Only geometric matchings on the original packet are required.
Issuance uses their padded version. -/
def OnRegime (ha : r.Affine) (E : IntermediateField f.π.F ℂ_[p])
    (B : Disk l.T ℂ_[p]) (t d : ℕ) (place : Reverse.Place p) (pair : Pair p Y)
    (L : RationalRows.ListBound H (F.slots ρ f.π.a)) (hv : V.Fits B)
    (he : A.rate.exponent + A.exponent ≤ C₁) (w : ∀ j, Working (O j))
    (S : MarkedWires.Shape) (width : ℝ) (R₀ t₀ : ℕ) (δ : ℝ) (z₀ : Regime) : Prop :=
  let Bc := JointPlan.Frame.distanceCap S width r.window.lambda₀ t₀
  ∃ b : GateSequence r E B t d Y H w z₀,
  ∃ φ : b.PhysicalMatching L hv place pair he,
    let g := b.priced L hv place pair he (b.toMatching φ)
    ∀ q : Selected g.data, ∀ sel, (design ha q.costs z₀).plan.Selected sel →
    ∀ u₀ : ((design ha q.costs z₀).plan.experiments sel).s.Schedule,
    ∀ M : ∀ j, g.modesAt q u₀ j, (∀ j, g.Issued q u₀ j (M j)) →
      g.Installed q u₀ M S width R₀ t₀ δ Bc

/-- Each choice can be subject to further lower bounds. No marking count,
exponent pair, cloud position or phase is used to make these choices. -/
theorem of_uniform_depths (hδ : 0 < δ)
    {Z : Type} [Finite Z] {U : Z → Type} [∀ z, Fintype (U z)]
    (I : ∀ z, U z → Type) [∀ z q, Finite (I z q)]
    {Z' : Type} [Finite Z'] {J : Z' → Type} [∀ z, Finite (J z)]
    (pages : ∀ z, J z → Type) [∀ z j, Finite (pages z j)] (length : ℝ) :
    let Bc := JointPlan.Frame.distanceCap S width r.window.lambda₀ t₀
    let hB : 0 ≤ Bc := JointPlan.Frame.distanceCap_nonneg
    let fee := Book.accuracy (PassiveWindows.allowance (δ / 100) Bc / 4 / 2)
      (5 * Request.count (2 * f.π.a) d)
    (∀ c : ℕ, 1 ≤ c → GridDepth c → 0 < fee →
      ∀ᶠ N : ℕ in atTop, (∀ z, SamplePages.Seats length (pages z) N) →
      ∀ᶠ J₀ : ℝ in atTop, 0 ≤ J₀ →
      (∀ z, Budget (I z) N Grid.ScaleCap.width J₀ (wireAmplitude (I z) N J₀ Grid.ScaleCap) fee) →
      ∀ᶠ D₀ : ℝ in atTop, ∀ hl : 0 < D₀,
        Lengths.span ((N : ℝ) * N) (1 / 2) J₀ (fee / 4) ≤ D₀ →
      ∀ᶠ C : ℝ in atTop, ∀ hc : 0 < C, ((c + 3 : ℕ) : ℝ) ≤ C →
        let z₀ := regime r.window.toBand (2 * f.π.a) d hδ hB hl hc
        z₀.ε = fee / 2 → 1 - r.window.toBand.δ / 2 ≤ z₀.βmax → 0 < z₀.lo → 0 < z₀.hi →
        (∀ᶠ k : ℝ in atTop, (∀ β ≤ z₀.βmax, Nonempty (WindowCalendar z₀ k β)) ∧
          (∀ β ≤ z₀.βmax, k ^ β ≤ z₀.C * k) ∧
          ∀ β ≤ z₀.βmax, ∀ x : ℂ, ‖x‖ ≤ Real.exp (-z₀.C * k) → x ∈ specDom (k ^ β)) →
        OnRegime ha E B t d place pair L hv he w S width R₀ t₀ δ z₀) →
      PhysicalPrograms ha E B t d place pair L hv he w S width R₀ t₀ hδ := by
  intro Bc hB fee run
  obtain ⟨c, hc, grid⟩ := stage_geometry
  have positive : 0 < fee :=
    Book.accuracy_pos (div_pos (div_pos (allowance_pos (div_pos hδ (by norm_num)) hB)
      (by norm_num)) (by norm_num)) (Book.groups_pos (2 * f.π.a) d)
  obtain ⟨N, seats, hN⟩ :=
    ((SamplePages.uniform_seating length pages).and (run c hc grid positive)).exists
  obtain ⟨_, budgets⟩ :=
    regime_at_cap S width r.window.toBand t₀ (2 * f.π.a) d hδ I
      (fun _ => N) (fun _ => Grid.ScaleCap)
  obtain ⟨J₀, ⟨hJ, ⟨bill⟩, spans⟩, hJ'⟩ := (budgets.and (hN seats)).exists
  obtain ⟨D₀, ⟨hl, _, hs, depths⟩, hD⟩ :=
    ((spans N (1 / 2)).and (hJ' hJ bill)).exists
  obtain ⟨C, ⟨hp, hd, heq, hu, hlo, hhi, ht⟩, hC⟩ :=
    ((depths ((c + 3 : ℕ) : ℝ)).and (hD hl hs)).exists
  obtain ⟨b, φ, h⟩ := hC hp hd heq hu hlo hhi ht
  exact ⟨Bc, D₀, C, le_rfl, hl, hp, b, b.toMatching φ, h⟩

end PhysicalPrograms
end
end SectionConjecture.LogBound.TorusLevels
