import SectionConjecture.LogBound.PriceRows.ProgramCalendars
import SectionConjecture.LogBound.PriceRows.ProgramTerms
import SectionConjecture.LogBound.TorusLevels.GateTables
import SectionConjecture.LogBound.TorusLevels.PacketModes

/-!
# Prescribed counts on a packet

Trchoice 351, Proof-PrescribedRows §§3, 6–7. At the chosen scale,
index all tests by the active triples with their finite refinements.
Put the raw window count in both the length and the price, using
the stack size of the two terms only in the latter.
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

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k]
  [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {B : Disk l.T ℂ_[p]} {W : Set (D.S → ℂ_[p])} {t i : ℕ}

open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open MarkedDraws
attribute [local instance] Packet.ground Packet.tower

open MarkedCentres PriceRows Scales TorusCharts
attribute [local instance] Minors.field Minors.number Minors.finite
open MeasureTheory VolumeComparison ReceiverCost
open scoped EmbeddingLaw
open Marking Vertical AGp.Mark JointPlan PeriodBoxes Sampling
attribute [local instance] Packet.positive probability

variable [Algebra f.π.F ℂ]
attribute [local instance] Model.space Model.prob Model.aux Model.markov
open RowLaws PadicSchanuel.LocalWeights VolumeComparison.PriceSelection
attribute [local instance] Observation.space JointPlan.Source.finite
open RowAssembly PriceBounds CostedLists MarkedSelection
open RowExtension ThermalSamples MarkedCatalogue CatalogueLevels
variable {d : ℕ} {Y : Roof qbar Set.univ}
open RowAssembly.Lists
namespace PricePlan

variable {U : Opens D} {w : Working U} (g : PricePlan r E B t w)
  (P : Packet r E D B U.W t i w.w.q)

open Construction ProgramModes

omit [Algebra f.π.F ℂ] in
/-- The window threshold can be included in the delay of the price
plan without reference to a packet, a mesh or a replica. -/
theorem calendar_threshold (r : Stages f C₁) (z : Regime)
    (hz : 1 - r.window.δ / 2 ≤ z.βmax) :
    ∃ i₀, ∀ i ≥ i₀, ∀ N, Nonempty (Calendars r.window.toBand N (r.round.k i) z) :=
  eventually_atTop.mp (r.round.increasing.tendsto_atTop.eventually
    (eventually_calendars r.window.toBand z hz))

abbrev Active := r.window.toBand.ProgramMode g.depth × Fin g.extra

variable (hi : g.threshold ≤ i) {z : Regime}
  (V : Calendars r.window.toBand g.depth (r.round.k i) z)
  (T : ProgramTerms (2 * f.π.a) d g.Active)

/-- Actual counts for the entire ordered table, before choosing a
successful cloud. The common length across alternatives is imposed
later, by copying. -/
def packetCounts : g.Counts d where
  alts _ := g.Active
  finite _ := inferInstanceAs (Fintype g.Active)
  number _ := r.window.toBand.programLabels g.depth g.extra
  start j := (g.modes P hi).start V j (T.delay j)
  three j := (g.modes P hi).three V j (T.delay j)
  len n j ν y := (T.marks j ν y : ℕ) * (((V y.1).raw j).window n : ℕ)
  positive _ _ _ _ _ := Nat.mul_pos (PNat.pos _) (PNat.pos _)
  rows := T.rows
  windows n j _ y _ := ((V y.1).raw j).window n

variable {g P hi V T} {j n : ℕ}

namespace packetCounts

/-- All the rounded window counts and the full ordered list of
cutoffs are available on the raw tail. -/
theorem ready (hn : (g.packetCounts P hi V T).start j ≤ n) :
    T.delay j ≤ n ∧ (g.modes P hi).Ready V j n :=
  ⟨(le_max_left _ _).trans hn, ProgramModes.ready hn⟩

variable (g P hi V T) (j : ℕ) (ν : Request (2 * f.π.a) d) (y : g.Active) (b : LogBound.Test)

theorem windows_bounded :
    ∃ W, ∀ᶠ n in atTop, ((g.packetCounts P hi V T).windows n j ν y b : ℕ) ≤ W := by
  obtain ⟨W, hW⟩ := ProgramModes.bounded V y.1
  exact ⟨W, hW j⟩

theorem length_bounded :
    ∃ L, ∀ᶠ n in atTop, (g.packetCounts P hi V T).len n j ν y ≤ L := by
  obtain ⟨W, hW⟩ := ProgramModes.bounded V y.1
  exact ⟨(T.marks j ν y : ℕ) * W, (hW j).mono fun _ h => Nat.mul_le_mul_left _ h⟩

/-- Both orders are restored by the price recorded at the raw index. -/
theorem price (n : ℕ) :
    let w := ((V y.1).raw j).window n
    let p := T.pair n j ν y b
    let q := ((g.packetCounts P hi V T).price n j ν y b : ℝ)
    q = Output.Family.weight p.2.1 p.2.2 (w : ℕ) ∧
    q = Output.Family.weight p.2.2 p.2.1 (w : ℕ) :=
  T.weight n j ν y b _

/-- One envelope constant from the format suffices throughout
the ordered table. This uses the actual weight, including the
number of windows at the specified raw index. -/
theorem normalized (hn : (g.packetCounts P hi V T).start j ≤ n)
    (hF : 5 * (T.limit * (2 * z.lo / z.hi)) ≤ g.allowance * g.env.F) :
    MarkedCatalogue.normalization g.allowance ((g.packetCounts P hi V T).price n j ν y b) ≤
      g.env.F * (r.round.k i / (r.round.k i : ℝ) ^ y.1.exponent) ^ 2 := by
  have hw := (V y.1).square_le (((ready hn).2.2 y.1).2)
  refine normalization_le (V y.1).large.le ((V y.1).exponent.trans z.upper.le)
    g.allowance_pos ?_ hF
  change (((T.rows n j ν y b : ℕ) * (((V y.1).raw j).window n : ℕ) : ℕ) : ℝ) ≤ _
  rw [Nat.cast_mul, mul_assoc (T.limit : ℝ)]
  exact mul_le_mul (Nat.cast_le.mpr (T.rows_le n j ν y b)) hw (by positivity) (by positivity)

open Schanuel.ThermalPrice

/-- Simultaneously on the original thermal sample, for the whole
finite packet. Any thinning is already encoded in the map `τ`. -/
theorem issued {U₀ : Ultrafilter ℕ} {τ : ℕ → ℕ}
    {Y : ∀ i, Thermal (tick (τ i))} (s₀ : Sample (r.round.k i) U₀ τ Y) :
    ∀ᶠ l in U₀, ∀ (ν : Request (2 * f.π.a) d) (y : g.Active) (b : LogBound.Test),
      let a := g.packetCounts P hi V T
      let w := (s₀.priceBoard (V y.1) j).board
      let p := T.pair (τ l) j ν y b
      a.len (τ l) j ν y = (T.marks j ν y : ℕ) * w.P ∧
      (a.price (τ l) j ν y b : ℝ) = Output.Family.weight p.2.1 p.2.2 w.P ∧
      (a.price (τ l) j ν y b : ℝ) = Output.Family.weight p.2.2 p.2.1 w.P := by
  filter_upwards [s₀.all_counts j V] with l hl ν y b
  have he := (hl y.1).1
  have hp := price g P hi V T j ν y b (τ l)
  dsimp only at hp ⊢
  rw [he] at hp
  refine ⟨?_, hp⟩
  change (T.marks j ν y : ℕ) * (((V y.1).raw j).window (τ l) : ℕ) = _
  rw [he]
  rfl

open Volume

variable [NumberField f.π.F] [HasFullValueGroup]
  {b₀ : TraceBounds f.π.a} {C₀ η : ℝ} {N : ℕ}

/-- At the prescribed sizes the proof of a common bound on all
successful entries needs no additional cloud hypotheses on lengths,
prices or allowances. -/
theorem fits (a : (g.packetCounts P hi V T).Gates P b₀ Y)
    (ht : b₀.Ready w.w r E D B U.W t i C₀) (hc : C₀ ≤ g.env.C)
    (hp : a.Prices) (pool : Fountain p) (cloud : Cloud w.w P d (g.params i P) Y N)
    (alt : Request (2 * f.π.a) d → LogBound.Test → g.Active)
    (I : Request (2 * f.π.a) d → LogBound.Test → Type)
    (tails : ∀ ν b, I ν b → Decay) (hη : 0 < η) (herr : g.error = η ^ 2 / 12)
    (hs : ∀ ν b t, (tails ν b t).start ≤ g.cutoff ∧ (tails ν b t).bound g.cutoff ^ 2 ≤ 2 * g.error)
    {l₀ : Filter ℕ} (hl : l₀ ≤ atTop) :
    let x := a.programs ht hc hp
    let s₀ := x.strikes alt I tails hη herr hs
    ∃ B, ∀ᶠ n in l₀, ∀ hn : (g.packetCounts P hi V T).start j ≤ n,
      s₀.Fits (a.loss ht hc hp (pool := pool) (cloud := cloud)) B n hn := by
  refine a.eventually_fits ht hc hp pool cloud alt I tails hη herr hs ?_ ?_ ?_
  · intro ν y
    obtain ⟨L, hL⟩ := length_bounded g P hi V T j ν y
    exact ⟨L, hL.filter_mono hl⟩
  · exact fun ν b => ⟨T.limit, Eventually.of_forall fun n => T.rows_le n j ν (alt ν b) b⟩
  · intro ν b
    obtain ⟨W, hW⟩ := windows_bounded g P hi V T j ν (alt ν b) b
    exact ⟨W, hW.filter_mono hl⟩

end packetCounts
end PricePlan
end
end SectionConjecture.LogBound.TorusLevels
