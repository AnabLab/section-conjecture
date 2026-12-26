import SectionConjecture.LogBound.TorusLevels.InstalledSequence

/-!
# One regime for the issued programmes and the marked displays

Proof-NativePanel §§3–4, Proof-PrescribedRows §§5–6 and trperiod
1176–1183. Reserve one group per request and comparison. Choose
the tolerance and sampling thresholds before the arithmetic lists.
The same regime occurs on every selected schedule of those lists.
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
local instance physicalProgramsLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {d : ℕ} {Y : Roof qbar Set.univ}

open MarkedAgreement MarkedTransfer MarkedLimits
open RowAssembly.Lists

variable {place : Reverse.Place p} {pair : Pair p Y}
  {he : A.rate.exponent + A.exponent ≤ C₁}

open Construction ProductDisks PassiveWindows
open OAI.AlgebraicGeometry.ZilberPink.Nonstandard

local instance physicalProgramsDigit : Digit := ⟨2, Nat.prime_two⟩
local instance physicalProgramsArena : Arena.Facts := Arena.Facts.holds

variable {O : ℕ → Opens D} {w : ∀ j, Working (O j)}


namespace PhysicalPrograms

variable {δ Bc D₀ C : ℝ} (J : Band) (h d : ℕ)
  (hδ : 0 < δ) (hB : 0 ≤ Bc) (hl : 0 < D₀) (hc : 0 < C)

/-- The margin above all the sampled exponents is independent of
the tolerances for the five operand comparisons. -/
def regime : Regime :=
  nativeRegime h d (div_pos hδ (by norm_num : (0 : ℝ) < 100)) hB hl hc
    (show 1 - J.δ / 4 < 1 from sub_lt_self _ (by
      have := J.positive
      unfold Band.δ
      positivity))

theorem exponents : 1 - J.δ / 2 ≤ (regime J h d hδ hB hl hc).βmax := by
  change 1 - J.δ / 2 ≤ 1 - J.δ / 4
  unfold Band.δ
  linarith only [J.positive]

theorem accuracy : (regime J h d hδ hB hl hc).ε ≤
    Book.accuracy (PassiveWindows.allowance (δ / 100) Bc / 4 / 2) (5 * Request.count h d) :=
  nativeRegime_small h d (div_pos hδ (by norm_num : (0 : ℝ) < 100)) hB hl hc
    (regime J h d hδ hB hl hc).upper

end PhysicalPrograms

variable {S : MarkedWires.Shape} {width δ : ℝ} {R₀ t₀ : ℕ} {ha : r.Affine}

/-- The remaining arithmetic and geometric inputs at the shrinking
opens. The full cap may exceed the rank cap to bound the cold
representatives on the discarded lifts. -/
def PhysicalPrograms (ha : r.Affine) (E : IntermediateField f.π.F ℂ_[p])
    (B : Disk l.T ℂ_[p]) (t d : ℕ) (place : Reverse.Place p) (pair : Pair p Y)
    (L : RationalRows.ListBound H (F.slots ρ f.π.a)) (hv : V.Fits B)
    (he : A.rate.exponent + A.exponent ≤ C₁) (w : ∀ j, Working (O j))
    (S : MarkedWires.Shape) (width : ℝ) (R₀ t₀ : ℕ) (hδ : 0 < δ) : Prop :=
  ∃ (Bc D₀ C : ℝ) (hB : JointPlan.Frame.distanceCap S width r.window.lambda₀ t₀ ≤ Bc)
    (hl : 0 < D₀) (hc : 0 < C),
    let z₀ := PhysicalPrograms.regime r.window.toBand (2 * f.π.a) d hδ
      (JointPlan.Frame.distanceCap_nonneg.trans hB) hl hc
    ∃ b : GateSequence r E B t d Y H w z₀,
    ∃ φ : b.Matching L hv place pair he,
      let g := b.priced L hv place pair he φ
      ∀ q : Selected g.data, ∀ sel, (design ha q.costs z₀).plan.Selected sel →
      ∀ u₀ : ((design ha q.costs z₀).plan.experiments sel).s.Schedule,
      ∀ M : ∀ j, g.modesAt q u₀ j, (∀ j, g.Issued q u₀ j (M j)) →
        g.Installed q u₀ M S width R₀ t₀ δ Bc

/-- Use the guard only to recover the actual centres and report
positions. The arithmetic price list is fixed before using the
selected schedule. -/
theorem PhysicalPrograms.lists {hδ : 0 < δ}
    (h : PhysicalPrograms ha E B t d place pair L hv he w S width R₀ t₀ hδ)
    (X : MarkedAgreement.Plan s c A) (hi : X.Included E)
    (hk : Contains E L.ground.field) (hg : ∀ n, (O n).W ⊆ X.guard D) :
    ∃ (Bc : ℝ) (z₀ : Regime) (g : PriceSequence r E B t d place pair L hv he w),
      JointPlan.Frame.distanceCap S width r.window.lambda₀ t₀ ≤ Bc ∧
      z₀.ε ≤ Book.accuracy (PassiveWindows.allowance (δ / 100) Bc / 4 / 2)
        (5 * Request.count (2 * f.π.a) d) ∧
      ∀ q : Selected g.data, ∀ sel, (design ha q.costs z₀).plan.Selected sel →
      ∀ u₀ : ((design ha q.costs z₀).plan.experiments sel).s.Schedule,
        g.Realizes q u₀ S width R₀ t₀ δ Bc := by
  obtain ⟨Bc, D₀, C, hB, hl, hc, b, φ, hb⟩ := h
  have hn := JointPlan.Frame.distanceCap_nonneg.trans hB
  exact ⟨Bc, _, b.priced L hv place pair he φ, hB,
    PhysicalPrograms.accuracy r.window.toBand _ _ hδ hn hl hc,
    fun q sel hs u₀ => PriceSequence.realizes_of_installed hs X hi hk hg (hb q sel hs u₀)⟩

end
end SectionConjecture.LogBound.TorusLevels
