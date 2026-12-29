import SectionConjecture.LogBound.MarkedCatalogue.CoverPrices
import SectionConjecture.LogBound.TorusLevels.WindowPrograms

/-!
# Programs for the whole strike mesh

Proof-PrescribedRows §§1, 3 and 8, trchoice 348–360. Register the
price for the original windows. The length of the displayed list,
which may include additional multiplicities, is a separate count.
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
local instance gateProgramLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {d : ℕ} {Y : Roof qbar Set.univ}

open MarkedAgreement MarkedTransfer MarkedLimits
open RowAssembly.Lists

variable {place : Reverse.Place p} {pair : Pair p Y}
  {he : A.rate.exponent + A.exponent ≤ C₁}

open SignedSamples

namespace PricePlan

variable {U : Opens D} {w : Working U} (g : PricePlan r E B t w)
  (P : Packet r E D B U.W t i w.w.q)

/-- Error allowed per comparison after reserving the mesh cutoff. -/
def allowance : ℝ := g.error / (1 + g.cutoff)

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] [NumberField f.π.F] in
theorem allowance_pos : 0 < g.allowance :=
  div_pos g.error_pos (add_pos zero_lt_one g.cutoff_pos)

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] [NumberField f.π.F] in
theorem strike_bound {j : ℕ} (x : (g.mesh P j).mesh.Q) : |(x : ℝ)| ≤ g.cutoff := by
  have h := (g.mesh P j).range x x.property
  rw [abs_of_nonneg h.1]
  exact h.2

/-- The two integral counts of trchoice 351 precede the sign,
strike and order. They can vary with the cloud index. -/
structure Counts (d : ℕ) where
  alts : ℕ → Type
  [finite : ∀ j, Fintype (alts j)]
  number : ∀ j, alts j ↪ ↥(r.window.toBand.alternatives g.depth) × Fin g.extra
  start : ℕ → ℕ
  three : ∀ j, 3 ≤ start j
  len : ℕ → ∀ j, Request (2 * f.π.a) d → alts j → ℕ
  positive : ∀ n j, start j ≤ n → ∀ ν a, 0 < len n j ν a
  rows : ℕ → ∀ j, Request (2 * f.π.a) d → alts j → LogBound.Test → ℕ+
  windows : ℕ → ∀ j, Request (2 * f.π.a) d → alts j → LogBound.Test → ℕ+

namespace Counts

attribute [local instance] finite

variable {g P} (a : g.Counts d) (n j : ℕ) (ν : Request (2 * f.π.a) d)
  (y : a.alts j) (k₀ : LogBound.Test)

/-- The integer recorded in the table and used for both signs. -/
def price : ℕ := (a.rows n j ν y k₀ : ℕ) * (a.windows n j ν y k₀ : ℕ)

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] [NumberField f.π.F] in
theorem positive_price : 0 < (a.price n j ν y k₀ : ℝ) :=
  Nat.cast_pos.mpr (Nat.mul_pos (a.rows n j ν y k₀).2 (a.windows n j ν y k₀).2)

open OAI.NumberTheory.Transcendence.Schanuel.Presentation Schanuel.Pairing Pivot

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] [NumberField f.π.F] in
theorem price_eq {ι : Type} (u v : Term ι)
    (hr : (a.rows n j ν y k₀ : ℕ) =
      Fintype.card (Stack.Window.Rows (Branch.compile u) (Branch.compile v))) :
    (a.price n j ν y k₀ : ℝ) =
      Output.Family.weight u v (a.windows n j ν y k₀ : ℕ) := by
  rw [price, hr, Nat.cast_mul]
  rfl

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] [NumberField f.π.F] in
theorem price_bounded {l₀ : Filter ℕ}
    (hr : ∃ B, ∀ᶠ n in l₀, (a.rows n j ν y k₀ : ℕ) ≤ B)
    (hw : ∃ B, ∀ᶠ n in l₀, (a.windows n j ν y k₀ : ℕ) ≤ B) :
    ∃ B : ℕ, ∀ᶠ n in l₀, ∃ m : ℕ, m ≤ B ∧ (a.price n j ν y k₀ : ℝ) = m := by
  obtain ⟨R, hR⟩ := hr
  obtain ⟨W, hW⟩ := hw
  refine ⟨R * W, ?_⟩
  filter_upwards [hR, hW] with n hn hm
  exact ⟨_, Nat.mul_le_mul hn hm, rfl⟩

variable (P) in
/-- Addresses include all the normalized strikes and both orders. -/
abbrev Key (j : ℕ) := Presc (a.alts j) (g.mesh P j).mesh.Q (2 * f.π.a) d

end Counts

/-!
Section 23.8 and Proof-PrescribedRows §§1–4 and 8. Assemble a single
table from the unsigned gates and the complete marked fibres.
The choice of the negative readings is made before their eventual
price estimates, independently of the samples in a cloud.
-/

namespace Counts

attribute [local instance] finite

variable {g} (a : g.Counts d) (b₀ : TraceBounds f.π.a)

open Volume

/-- Unsigned gates at every address on the mesh. Before the start of
the replica there is no entry, and no price estimate is required. -/
structure Gates (Y : Roof qbar Set.univ) where
  blocks : ∀ n j, a.start j ≤ n → ∀ e : a.Key P j, e.test ≠ .H →
    Blocks w.w P (g.params i P) n j (a.len n j e.ν e.alt) g.cutoff
  u : ∀ n j, a.start j ≤ n → ∀ e : a.Key P j, e.test ≠ .H → (g.params i P).Λ
  one : ∀ n j hn e he, 1 ≤ (g.params i P).weight (u n j hn e he)
  arc : ∀ n j, a.start j ≤ n → ∀ e : a.Key P j, e.test = .H →
    ArcGates w.w P (g.params i P) n j (a.len n j e.ν e.alt) g.cutoff e.strike g.allowance
  support : ∀ n j hn e he, (arc n j hn e he).Supported Y b₀
    (a.price n j e.ν e.alt e.test) g.env

namespace Gates

variable {a P b₀} (b : a.Gates P b₀ Y)

/-- The two ordinary suites share their positions and weight. -/
def four (n j : ℕ) (hn : a.start j ≤ n) (e : a.Key P j) (he : e.test ≠ .H) :=
  FourData.ofGates (b.blocks n j hn e he) (b.u n j hn e he) (b.one n j hn e he)
    (g.strike_bound P e.strike) g.allowance_pos (a.price n j e.ν e.alt e.test)

/-- Only the two block estimates and the pointwise price of the
positive term are left for H. Offsets are chosen per fixed address. -/
structure Prices : Prop where
  common : ∀ j (e : a.Key P j) (he : e.test ≠ .H),
    ∃ M : ℝ, ∀ᶠ n in atTop, ∀ hn : a.start j ≤ n, ∃ σ,
      σ ∈ Set.Icc (1 - r.window.δ) (1 - r.window.δ / 2) ∧
        ∀ k, ((b.blocks n j hn e he k).marked g.allowance
          (a.price n j e.ν e.alt e.test) (g.strike_bound P e.strike)).CommonBudget g.env M
            (commonHeight w.w P) (commonRate w.w P σ) σ
  arc : ∀ j (e : a.Key P j) (he : e.test = .H),
    ∃ M : ℝ, ∀ᶠ n in atTop, ∀ hn : a.start j ≤ n,
      let x := b.arc n j hn e he
      (g.params i P).weight x.u ≤ (r.round.k i : ℝ) ^ x.α ∧
        x.Prices (a.price n j e.ν e.alt e.test) g.env M

variable {C₀ : ℝ} (ht : b₀.Ready w.w r E D B U.W t i C₀) (hc : C₀ ≤ g.env.C)

/-- The negative entries use the same cover as the raw gates.
The estimate for a fixed offset can be applied later. -/
def five (n j : ℕ) (hn : a.start j ≤ n) (e : a.Key P j) (he : e.test = .H) :
    (b.arc n j hn e he).Installed Y (a.price n j e.ν e.alt e.test) g.env := by
  haveI : NeZero (a.len n j e.ν e.alt) := ⟨(a.positive n j hn e.ν e.alt).ne'⟩
  exact Classical.choice (ht P _ Y n j _ _ _ _ _ (b.arc n j hn e he) g.env hc
    (b.support n j hn e he))

/-- The actual unpadded programs, with eventual budgets and
the two correct negative observations at every index. -/
def programs (hp : b.Prices) : g.WindowPrograms P d Y where
  alts := a.alts
  number := a.number
  start := a.start
  three := a.three
  len := a.len
  positive := a.positive
  weight n j ν y k := a.price n j ν y k
  hp := a.positive_price
  four := b.four
  five n j hn e he := (b.five ht hc n j hn e he).entry
  trace n j hn e he := (b.five ht hc n j hn e he).trace
  common := hp.common
  arc := by
    intro j e he
    obtain ⟨M, hM⟩ := hp.arc j e he
    refine ⟨M, ?_⟩
    filter_upwards [hM] with n hn hn'
    let z := b.five ht hc n j hn' e he
    obtain ⟨hu, hpr⟩ := hn hn'
    exact ⟨by rw [z.alpha, z.sigma]; exact (b.arc n j hn' e he).admits,
      by rw [z.alpha, z.mode]; exact hu, z.price M hpr⟩

end Gates
end Counts
end PricePlan
end
end SectionConjecture.LogBound.TorusLevels
