import SectionConjecture.LogBound.MarkedCatalogue.CommonFits
import SectionConjecture.LogBound.MarkedCatalogue.MeshCapacity
import SectionConjecture.LogBound.TorusLevels.RetainedPrices

/-!
# The finite list before sampling

Section 23.8, trchoice 378–421 and Proof-PrescribedRows §§3–4, 13.
Fix a list depth, angular dimensions, mesh accuracy and a uniform
bound for the other choices refining an exponent pair and mode.
The capacity must precede the packet and the replica. The actual
finite menu and all the row data can depend on both of them.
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
local instance pricePlanLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {d : ℕ} {Y : Roof qbar Set.univ}

open MarkedAgreement MarkedTransfer MarkedLimits
open RowAssembly.Lists

variable {place : Reverse.Place p} {pair : Pair p Y}
  {he : A.rate.exponent + A.exponent ≤ C₁}

open SignedSamples

/-- Choices shared by all packets of a finite list. The two dimensions
are specified before sampling. A further delay can impose other arithmetic
conditions on the packet. -/
structure PricePlan (r : Stages f C₁) (E : IntermediateField f.π.F ℂ_[p])
    (B : Disk l.T ℂ_[p]) (t : ℕ) {U : Opens D} (w : Working U) where
  depth : ℕ
  order : ℕ
  tolerance : ℝ
  positive : 0 < tolerance
  env : Envelope
  watch : Finset D.S
  delay : ℕ
  angles : ∀ i, Packet r E D B U.W t i w.w.q → ℕ × ℕ
  extra : ℕ
  cutoff : ℝ
  cutoff_pos : 0 < cutoff
  error : ℝ
  error_pos : 0 < error

namespace PricePlan

variable {U : Opens D} {w : Working U} (g : PricePlan r E B t w)

/-- The first usable packet of this list. -/
def threshold : ℕ := max (Rounded.start g.depth) g.delay

/-- One capacity for all packets, centres, replicas and cloud indices. -/
def capacity (d : ℕ) : ℕ :=
  Presc.capacity (2 * f.π.a) d ((r.window.toBand.alternatives g.depth).card * g.extra)
    g.cutoff g.error

/-- Fix the temperature levels on the packet, before drawing the labels. -/
def params (i : ℕ) (P : Packet r E D B U.W t i w.w.q) : Parameters :=
  r.round.parameters r.window.toBand g.depth i (g.angles i P).1 (g.angles i P).2

variable (P : Packet r E D B U.W t i w.w.q)

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] [NumberField f.π.F] in
/-- Every fixed alternative gets its own index, including repeated powers. -/
theorem powers (hi : g.threshold ≤ i) :
    (g.params i P).ListsPowers r.window.toBand g.depth (r.round.k i) :=
  Rounded.parameters_spec ((le_max_left _ _).trans hi)

/-- A single normalized mesh for each replica of the packet. -/
def mesh (j : ℕ) : StrikeMesh p g.cutoff g.error (signal (r.round.k i) j) :=
  Classical.choice (StrikeMesh.exists_mesh p g.cutoff_pos g.error_pos (units (P.two w.w) 0 j).R_pos)

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] [NumberField f.π.F] in
/-- At every raw cloud index and in either order, the strike has an
exact score at the weight of the indicated alternative. -/
theorem exact (hi : g.threshold ≤ i) :
    ∃ l : ↥(r.window.toBand.alternatives g.depth) ≃ (g.params i P).Λ, ∀ a,
      let v := (g.params i P).weight (l a)
      v = (r.round.k i : ℝ) ^ (a.val.1 : ℝ) ∧ 1 ≤ v ∧
        ∀ j x, x ∈ (g.mesh P j).mesh.Q → ∀ n, (units (P.two w.w) n j).R * x ∈ scoreGrid p v := by
  obtain ⟨l, hl⟩ := g.powers P hi
  exact ⟨l, fun a => ⟨(hl a).1, (hl a).2.1, fun j x hx _ =>
    scoreGrid_of_integral ((g.mesh P j).exact x hx) ((g.params i P).positive _) (hl a).2.2⟩⟩

/-- Supply the physical rows for every entry. Different replicas may
retain different refinements of the finite list. A numbering of the
refinements over each triple suffices for the uniform count. -/
def prescribe (d : ℕ) (Y : Roof qbar Set.univ)
    (alts : ℕ → Type) [∀ j, Finite (alts j)]
    (number : ∀ j, alts j ↪ ↥(r.window.toBand.alternatives g.depth) × Fin g.extra)
    (start : ℕ → ℕ) (three : ∀ j, 3 ≤ start j)
    (len : ℕ → ℕ → Request (2 * f.π.a) d → ℕ)
    (weight : ℕ → ∀ j, Request (2 * f.π.a) d → alts j → LogBound.Test → ℝ)
    (hp : ∀ n j ν a k, 0 < weight n j ν a k)
    (four : ∀ n j, start j ≤ n →
      ∀ e : Presc (alts j) (g.mesh P j).mesh.Q (2 * f.π.a) d, e.test ≠ .H →
      FourData w.w P (g.params i P) n j (len n j e.ν) ((units (P.two w.w) n j).R * e.strike)
        (weight n j e.ν e.alt e.test))
    (five : ∀ n j, start j ≤ n →
      ∀ e : Presc (alts j) (g.mesh P j).mesh.Q (2 * f.π.a) d, e.test = .H →
      FiveData w.w P (g.params i P) Y n j (len n j e.ν) ((units (P.two w.w) n j).R * e.strike)
        (weight n j e.ν e.alt e.test)) :
    Prescribed w.w P d (g.params i P) Y (g.capacity d) where
  A := alts
  Q j := (g.mesh P j).mesh.Q
  start := start
  three := three
  len := len
  weight := weight
  weight_pos := hp
  four := four
  five := five
  count j := by
    apply Presc.count_le _ _ _ (g.mesh P j).size
    have h := Nat.card_le_card_of_injective _ (number j).injective
    rw [Nat.card_prod, Nat.card_fin, Nat.card_eq_fintype_card (α := ↥(r.window.toBand.alternatives g.depth)),
      Fintype.card_coe] at h
    exact h

variable (L hv he place pair)

/-- The remaining data at one family of centres. For the common estimates
only a fixed entry has to be priced. The arc estimate is the output of
pricing the moving five-term programs. -/
structure Priced (C : ∀ a : P.Label, Centre P a H) where
  rows : Prescribed w.w P d (g.params i P) Y (g.capacity d)
  listed : ∀ j, (g.mesh P j).mesh.Q ⊆ rows.Q j
  loss :
    let _ := place.valuation
    let h := front L r he g.order U w g.watch g.env
    let v := (TorusSamples.initial L hv h P d (g.params i P) Y C g.order).level
    rows.LossReads place.phases (baseLevel v C g.order pair).cloud
  common : ∀ j (e : Presc (rows.A j) (rows.Q j) (2 * f.π.a) d) (he : e.test ≠ .H),
    ∃ M : ℝ, ∀ᶠ n in atTop, ∀ hn : rows.start j ≤ n, ∃ σ,
      σ ∈ Set.Icc (1 - r.window.δ) (1 - r.window.δ / 2) ∧
        ∀ a, ((rows.four n j hn e he).rows a).CommonBudget g.env M
          (commonHeight w.w P) (commonRate w.w P σ) σ
  arc :
    let _ := place.valuation
    let s := rows.series place.phases
    ∀ j, ∀ u : ℕ → ℕ, StrictMono u → ∀ y : ∀ m, (s (u m) j).J,
      ∃ M : ℝ, ∃ᶠ m in atTop,
        r.window.admits ((s (u m) j).α (y m)) ((s (u m) j).σ (y m)) ∧
          ((s (u m) j).arc (y m)).Fits g.env M

/-- Only sufficiently late accurate packets of this particular list are
used. The same capacity and envelope apply at every family of centres. -/
abbrev Catalogue (d : ℕ) :=
  ∀ i, g.threshold ≤ i → Accurate r D g.watch i →
    ∀ (P : Packet r E D B U.W t i w.w.q) (C : ∀ a : P.Label, Centre P a H),
      g.Priced (d := d) L hv place pair he P C

variable {L hv he place pair} (z : g.Catalogue L hv place pair he d)

/-- Install the readings themselves in the list. The common price estimate
on moving subsequences uses the uniform endpoint of the exponent band. -/
def list (z : g.Catalogue L hv place pair he d) : ListData r E B t d place pair L hv he w where
  order := g.order
  tolerance := g.tolerance
  positive := g.positive
  capacity := g.capacity d
  env := g.env
  watch := g.watch
  params := g.params
  threshold := g.threshold
  program := by
    let _ := place.valuation
    intro _ _ i hi ha P C
    let q := z i hi ha P C
    refine ⟨q.rows.series place.phases, q.rows.table place.phases _ q.loss, ?_, q.arc⟩
    obtain ⟨a, hw, hu, -⟩ := (g.powers P hi).exponents
    exact q.rows.common_of_powers place.phases g.env a hw hu q.common

/-- These are the parameters of the actual list, so the schedule lemmas
apply without a further choice of exponents or levels. -/
theorem list_powers : (g.list z).ListsPowers g.depth :=
  fun _ hi _ P => g.powers P hi

open Flags Volume

variable {g P}

/-- The thresholds for each request and test can use its own tail
estimates. Their strikes belong to this prescription, and the allowance
is the same for every replica. -/
theorem Priced.thresholds {C : ∀ a : P.Label, Centre P a H}
    (q : g.Priced (d := d) L hv place pair he P C) (j : ℕ)
    {I : Type*} (A : I → Decay) {s : ℝ} (hs : 0 < s) (he : g.error = s ^ 2 / 12)
    (ht : ∀ a, (A a).start ≤ g.cutoff ∧ (A a).bound g.cutoff ^ 2 ≤ 2 * g.error) :
    ∃ t : Thresholds A s, t.mesh.Q ⊆ q.rows.Q j ∧ t.allowance = g.error / (1 + g.cutoff) ∧
      0 ∈ t.mesh.Q ∧ ∀ x ∈ t.mesh.Q, signal (r.round.k i) j * x ∈ scoreGrid p 1 := by
  have hm : ∃ m : StrikeMesh p g.cutoff (s ^ 2 / 12) (signal (r.round.k i) j),
      m.mesh.Q ⊆ q.rows.Q j := by
    rw [← he]
    exact ⟨g.mesh P j, q.listed j⟩
  obtain ⟨m, hl⟩ := hm
  have hr : ∀ x ∈ m.mesh.Q, x ∈ Set.Icc 0 m.mesh.M := by rw [m.cutoff]; exact m.range
  have hb : ∀ a, (A a).start ≤ m.mesh.M ∧ (A a).bound m.mesh.M ^ 2 ≤ 2 * (s ^ 2 / 12) := by
    rw [m.cutoff, ← he]
    exact ht
  refine ⟨⟨hs, m.mesh, hr, hb⟩, hl, ?_, m.zero, m.exact⟩
  change s ^ 2 / 12 / (1 + m.mesh.M) = _
  rw [m.cutoff, he]

end PricePlan

end
end SectionConjecture.LogBound.TorusLevels
