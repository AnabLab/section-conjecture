import SectionConjecture.LogBound.TorusLevels.GatePrograms

/-!
# The registered readings of the gate programs

Proof-PrescribedRows §§3, 4 and 7–9. Both price scales are the signal
of the actual packet. The allowance is the one reserved at the mesh.
Verify the equalities on all successful samples, before any further
restriction on the cloud or choice of alternative.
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
local instance gateTableLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {d : ℕ} {Y : Roof qbar Set.univ}

open MarkedAgreement MarkedTransfer MarkedLimits
open RowAssembly.Lists

variable {place : Reverse.Place p} {pair : Pair p Y}
  {he : A.rate.exponent + A.exponent ≤ C₁}

open SignedSamples

namespace PricePlan

variable {U : Opens D} {w : Working U} (g : PricePlan r E B t w)
  (P : Packet r E D B U.W t i w.w.q)

namespace Counts

attribute [local instance] finite WindowPrograms.finite

variable {g} (a : g.Counts d) (b₀ : TraceBounds f.π.a)

open Volume

namespace Gates

variable {a P b₀} (b : a.Gates P b₀ Y)
  {C₀ : ℝ} (ht : b₀.Ready w.w r E D B U.W t i C₀) (hc : C₀ ≤ g.env.C)
  (hp : b.Prices) {j n N : ℕ} {η : ℝ} [HasFullValueGroup] {pool : Fountain p}
  {cloud : Cloud w.w P d (g.params i P) Y N}

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] [NumberField f.π.F] [HasFullValueGroup] in
/-- The same block gives both signed suites, with the original
window order repeated to the common length. -/
theorem common_rows (hn : a.start j ≤ n) (e : a.Key P j) (he : e.test ≠ .H) :
    let z := (b.programs ht hc hp).rows.four n j hn e he
    let c := WindowCopies.common (a.positive n j hn e.ν) e.alt
    z.rows = fun k => ((b.blocks n j hn e he k).marked g.allowance
      (a.price n j e.ν e.alt e.test) (g.strike_bound P e.strike)).pad c := rfl

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] [NumberField f.π.F] [HasFullValueGroup] in
/-- Recover the two actual blocks, the mode and the exponents,
without identifying an entry from its numerical price. -/
theorem arc_rows (hn : a.start j ≤ n) (e : a.Key P j) (he : e.test = .H) :
    let z := (b.programs ht hc hp).rows.five n j hn e he
    let x := b.arc n j hn e he
    let c := WindowCopies.common (a.positive n j hn e.ν) e.alt
    let W := (a.price n j e.ν e.alt e.test : ℝ)
    z.lead = (fun k => (x.lead W k).pad c) ∧
    z.internal = (fun k => (x.internal W k).pad c) ∧
    z.u = x.u ∧ z.α = x.α ∧ z.σ = x.σ := by
  let y := b.five ht hc n j hn e he
  let c := WindowCopies.common (a.positive n j hn e.ν) e.alt
  exact ⟨congrArg (fun f k => (f k).pad c) y.lead, congrArg (fun f k => (f k).pad c) y.internal,
    y.mode, y.alpha, y.sigma⟩

omit [HasFullValueGroup] [CharZero k] [Algebra.IsAlgebraic ℚ k] [NumberField f.π.F] in
theorem allowance (hn : a.start j ≤ n) (e : a.Key P j) :
    (∀ he, ((b.programs ht hc hp).four n j hn e he).allowance = g.allowance) ∧
    (∀ he, ((b.programs ht hc hp).five n j hn e he).allowance = g.allowance) :=
  ⟨fun _ => rfl, fun he => (b.five ht hc n j hn e he).allowance⟩

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] in
/-- The two trace equalities are available on any cloud for this packet. -/
theorem loss : (b.programs ht hc hp).rows.LossReads pool cloud := by
  let x := b.programs ht hc hp
  apply x.rows.lossReads_of_rows
  intro n j hn e he
  exact (x.five n j hn e he).onRows_pad (WindowCopies.common (x.positive n j hn e.ν) e.alt)
    (x.trace n j hn e he)

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] in
/-- At every actual position both scales and the fee are the
prescribed ones. The proof reads the same table on the same sample. -/
theorem checked (pool : Fountain p) (cloud : Cloud w.w P d (g.params i P) Y N)
    (hn : a.start j ≤ n) (e : a.Key P j) :
    let x := (b.programs ht hc hp).rows
    let y := (x.table pool cloud (b.loss ht hc hp)).data j n ⟨e, hn⟩
    y.strike = e.strike ∧ ∀ z (hz : Success cloud (x.series pool) j (n := n) z),
      Reads (x.series pool n j) z e.test (signal (r.round.k i) j) (signal (r.round.k i) j)
        (a.price n j e.ν e.alt e.test) g.allowance (y.see z hz) := by
  let x := (b.programs ht hc hp).rows
  have hr : x.LossReads pool cloud := b.loss ht hc hp
  let y := (x.table pool cloud hr).data j n ⟨e, hn⟩
  have ha : y.allowance = g.allowance := by
    by_cases he : e.test = .H
    · exact (x.table_allowance_of_eq hr ⟨e, hn⟩ he).trans (b.allowance ht hc hp hn e |>.2 he)
    · exact (x.table_allowance_of_ne hr ⟨e, hn⟩ he).trans (b.allowance ht hc hp hn e |>.1 he)
  refine ⟨x.table_strike hr ⟨e, hn⟩, ?_⟩
  intro z hz
  have h := y.checked z hz
  rw [ha] at h
  unfold y at h
  rw [x.table_test, x.table_weight, x.table_Rp, x.table_Rc] at h
  exact h

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] in
/-- Bounded raw counts imply the required joint bound on the cloud.
There is no extra price or allowance condition to check after copying. -/
theorem eventually_fits (pool : Fountain p) (cloud : Cloud w.w P d (g.params i P) Y N)
    (alt : Request (2 * f.π.a) d → LogBound.Test → a.alts j)
    (I : Request (2 * f.π.a) d → LogBound.Test → Type)
    (tails : ∀ ν b, I ν b → Decay) (hη : 0 < η) (herr : g.error = η ^ 2 / 12)
    (hs : ∀ ν b t, (tails ν b t).start ≤ g.cutoff ∧ (tails ν b t).bound g.cutoff ^ 2 ≤ 2 * g.error)
    {l₀ : Filter ℕ} (hlen : ∀ ν y, ∃ B, ∀ᶠ n in l₀, a.len n j ν y ≤ B)
    (hr : ∀ ν k, ∃ B, ∀ᶠ n in l₀, (a.rows n j ν (alt ν k) k : ℕ) ≤ B)
    (hw : ∀ ν k, ∃ B, ∀ᶠ n in l₀, (a.windows n j ν (alt ν k) k : ℕ) ≤ B) :
    let x := b.programs ht hc hp
    let s₀ := x.strikes alt I tails hη herr hs
    ∃ B, ∀ᶠ n in l₀, ∀ hn : a.start j ≤ n,
      s₀.Fits (b.loss ht hc hp (pool := pool) (cloud := cloud)) B n hn := by
  let x := b.programs ht hc hp
  let s₀ := x.strikes alt I tails hη herr hs
  refine x.eventually_fits s₀ (b.loss ht hc hp) hlen
    (fun ν k => a.price_bounded j ν (alt ν k) k (hr ν k) (hw ν k)) ?_
  refine Eventually.of_forall fun n hn ν k dir z => ?_
  have h := b.allowance ht hc hp hn (s₀.presc ν k dir z)
  have he : (s₀.mesh ν k).allowance = g.allowance :=
    (x.strikes_exact alt I tails hη herr hs ν k).2
  exact ⟨fun hh => ((h.1 hh).trans he.symm).le, fun hh => ((h.2 hh).trans he.symm).le⟩

end Gates
end Counts

variable {g P}

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] in
/-- At a fixed open choose the trace constants once, before the
envelope and the first usable packet are fixed in the price plan. -/
theorem trace_thresholds (w : Working U) (r : Stages f C₁) (b₀ : TraceBounds f.π.a)
    (t : ℕ) : ∃ (C₀ : ℝ) (I : ℕ), 0 ≤ C₀ ∧ ∀ g : PricePlan r E B t w,
      I ≤ g.delay → ∀ i, g.threshold ≤ i → b₀.Ready w.w r E D B U.W t i C₀ := by
  obtain ⟨C₀, hc, h⟩ := b₀.eventually_ready (E := E) (D := D) (B := B) (W := U.W) w.w r t
  obtain ⟨I, hI⟩ := eventually_atTop.1 h
  exact ⟨C₀, I, hc, fun g hg i hi => hI i (hg.trans ((le_max_right _ _).trans hi))⟩

/-- Data for one family of centres, with the budgets proved on
the original unsigned blocks. -/
structure PacketGates (g : PricePlan r E B t w) (P : Packet r E D B U.W t i w.w.q)
    (d : ℕ) (Y : Roof qbar Set.univ) (b₀ : TraceBounds f.π.a) where
  counts : g.Counts d
  gates : counts.Gates P b₀ Y
  prices : gates.Prices

variable (L hv he place pair) {b₀ : TraceBounds f.π.a} {C₀ : ℝ}

/-- Assemble all prescribed tables at the very centres of each
accurate packet. Applying `list` gives the series, the successful
readings and the moving prices. The original gates remain accessible
at each table address. -/
def ofGates (ht : ∀ i, g.threshold ≤ i → b₀.Ready w.w r E D B U.W t i C₀)
    (hc : C₀ ≤ g.env.C)
    (raw : ∀ i, g.threshold ≤ i → Accurate r D g.watch i →
      ∀ P : Packet r E D B U.W t i w.w.q, (∀ a : P.Label, Centre P a H) →
        g.PacketGates P d Y b₀) : g.Catalogue L hv place pair he d :=
  fun i hi ha P C =>
    let b := raw i hi ha P C
    (b.gates.programs (ht i hi) hc b.prices).priced L hv place pair he C
end PricePlan
end
end SectionConjecture.LogBound.TorusLevels
