import SectionConjecture.LogBound.MarkedCatalogue.PadRows
import SectionConjecture.LogBound.MarkedCatalogue.PrescribedKeys
import SectionConjecture.LogBound.TorusLevels.PricePlan
import SectionConjecture.LogBound.TorusLevels.IssuedKeys

/-!
# Pricing one set of prescribed windows

Sections 22–23 and Proof-PrescribedRows §§3–9. Prescribe both
orders at each strike, with one unpadded list per alternative.
A single eventual bound at each fixed entry suffices for pricing
the catalogue on arbitrary moving subsequences.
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
local instance windowProgramLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {d : ℕ} {Y : Roof qbar Set.univ}

open MarkedAgreement MarkedTransfer MarkedLimits
open RowAssembly.Lists

variable {place : Reverse.Place p} {pair : Pair p Y}
  {he : A.rate.exponent + A.exponent ≤ C₁}

open SignedSamples

namespace PricePlan

variable {U : Opens D} {w : Working U} (g : PricePlan r E B t w)
  (P : Packet r E D B U.W t i w.w.q)

/-- Before replication each alternative may use its own number of
marked windows. Each fixed H entry has its actual negative readings
and uniform prices in the cloud tail. -/
structure WindowPrograms (d : ℕ) (Y : Roof qbar Set.univ) where
  alts : ℕ → Type
  [finite : ∀ j, Fintype (alts j)]
  number : ∀ j, alts j ↪ ↥(r.window.toBand.alternatives g.depth) × Fin g.extra
  start : ℕ → ℕ
  three : ∀ j, 3 ≤ start j
  len : ℕ → ∀ j, Request (2 * f.π.a) d → alts j → ℕ
  positive : ∀ n j, start j ≤ n → ∀ ν a, 0 < len n j ν a
  weight : ℕ → ∀ j, Request (2 * f.π.a) d → alts j → LogBound.Test → ℝ
  hp : ∀ n j ν a k, 0 < weight n j ν a k
  four : ∀ n j, start j ≤ n →
    ∀ e : Presc (alts j) (g.mesh P j).mesh.Q (2 * f.π.a) d, e.test ≠ .H →
    FourData w.w P (g.params i P) n j (len n j e.ν e.alt)
      ((units (P.two w.w) n j).R * e.strike) (weight n j e.ν e.alt e.test)
  five : ∀ n j, start j ≤ n →
    ∀ e : Presc (alts j) (g.mesh P j).mesh.Q (2 * f.π.a) d, e.test = .H →
    FiveData w.w P (g.params i P) Y n j (len n j e.ν e.alt)
      ((units (P.two w.w) n j).R * e.strike) (weight n j e.ν e.alt e.test)
  trace : ∀ n j hn e he, let x := five n j hn e he
    x.loss.OnRows x.lead x.internal
  common : ∀ j (e : Presc (alts j) (g.mesh P j).mesh.Q (2 * f.π.a) d) (he : e.test ≠ .H),
    ∃ M : ℝ, ∀ᶠ n in atTop, ∀ hn : start j ≤ n, ∃ σ,
      σ ∈ Set.Icc (1 - r.window.δ) (1 - r.window.δ / 2) ∧
        ∀ a, ((four n j hn e he).rows a).CommonBudget g.env M
          (commonHeight w.w P) (commonRate w.w P σ) σ
  arc : ∀ j (e : Presc (alts j) (g.mesh P j).mesh.Q (2 * f.π.a) d) (he : e.test = .H),
    ∃ M : ℝ, ∀ᶠ n in atTop, ∀ hn : start j ≤ n,
      let x := five n j hn e he
      r.window.admits x.α x.σ ∧ (g.params i P).weight x.u ≤ (r.round.k i : ℝ) ^ x.α ∧
        x.ArcBudget g.env M

namespace WindowPrograms

attribute [local instance] finite

variable {g P} (a : g.WindowPrograms P d Y)

/-- Use identical copies for all entries of one alternative and request. -/
def rows : Prescribed w.w P d (g.params i P) Y (g.capacity d) :=
  g.prescribe P d Y a.alts a.number a.start a.three
    (fun n j ν => WindowCopies.length (a.len n j ν)) a.weight a.hp
    (fun n j hn e he =>
      (a.four n j hn e he).pad (WindowCopies.common (a.positive n j hn e.ν) e.alt))
    (fun n j hn e he =>
      (a.five n j hn e he).pad (WindowCopies.common (a.positive n j hn e.ν) e.alt))

variable (L hv he place pair)

/-- The offset for a fixed entry may depend on the replica.
The negative readings hold on every successful draw. -/
def priced (C : ∀ a : P.Label, Centre P a H) :
    g.Priced (d := d) L hv place pair he P C where
  rows := a.rows
  listed _ := Set.Subset.rfl
  loss := by
    let _ := place.valuation
    apply a.rows.lossReads_of_rows
    intro n j hn e he
    exact (a.five n j hn e he).onRows_pad (WindowCopies.common (a.positive n j hn e.ν) e.alt)
      (a.trace n j hn e he)
  common := a.common
  arc := by
    let _ := place.valuation
    exact a.rows.arc place.phases g.env a.arc

open Volume

variable {j N : ℕ} {η : ℝ} [HasFullValueGroup] {pool : Fountain p}
  {cloud : Cloud w.w P d (g.params i P) Y N}

/-- Install the very same strike set at the accuracy of the comparison. -/
def tableMesh (g : PricePlan r E B t w) (P : Packet r E D B U.W t i w.w.q)
    (j : ℕ) (he : g.error = η ^ 2 / 12) :
    {m : StrikeMesh p g.cutoff (η ^ 2 / 12) (signal (r.round.k i) j) //
      m.mesh.Q = (g.mesh P j).mesh.Q} := by
  rw [← he]
  exact ⟨g.mesh P j, rfl⟩

variable (alt : Request (2 * f.π.a) d → LogBound.Test → a.alts j)
  (I : Request (2 * f.π.a) d → LogBound.Test → Type)
  (tails : ∀ ν b, I ν b → Decay) (hη : 0 < η) (herr : g.error = η ^ 2 / 12)
  (ht : ∀ ν b t, (tails ν b t).start ≤ g.cutoff ∧
    (tails ν b t).bound g.cutoff ^ 2 ≤ 2 * g.error)

/-- The cutoff estimate installs the same mesh on every test.
Keep the given operand types, tails and chosen alternatives. -/
def strikes : a.rows.Strikes j η := by
  let m := (tableMesh g P j herr).val
  have hr : ∀ x ∈ m.mesh.Q, x ∈ Set.Icc 0 m.mesh.M := by rw [m.cutoff]; exact m.range
  have hb : ∀ ν b t, (tails ν b t).start ≤ m.mesh.M ∧
      (tails ν b t).bound m.mesh.M ^ 2 ≤ 2 * (η ^ 2 / 12) := by
    rw [m.cutoff, ← herr]
    exact ht
  exact ⟨alt, I, tails, fun ν b => ⟨hη, m.mesh, hr, hb ν b⟩,
    fun _ _ => (tableMesh g P j herr).property.subset⟩

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] [NumberField f.π.F] [HasFullValueGroup] in
theorem strikes_exact (ν b) :
    let t := (a.strikes alt I tails hη herr ht).mesh ν b
    t.mesh.Q = (g.mesh P j).mesh.Q ∧ t.allowance = g.error / (1 + g.cutoff) := by
  refine ⟨(tableMesh g P j herr).property, ?_⟩
  change η ^ 2 / 12 / (1 + (tableMesh g P j herr).val.mesh.M) = _
  rw [(tableMesh g P j herr).val.cutoff, herr]

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] in
/-- At a fixed replica the lengths and integral weights need only be
bounded separately. A common bound then works on the cloud filter,
including a restriction to the required square indices. -/
theorem eventually_fits (s₀ : a.rows.Strikes j η) (hr : a.rows.LossReads pool cloud)
    {l₀ : Filter ℕ}
    (hlen : ∀ ν y, ∃ B, ∀ᶠ n in l₀, a.len n j ν y ≤ B)
    (hw : ∀ ν b, ∃ B : ℕ, ∀ᶠ n in l₀, ∃ k : ℕ,
      k ≤ B ∧ a.weight n j ν (s₀.alt ν b) b = k)
    (hf : ∀ᶠ n in l₀, ∀ hn : a.start j ≤ n, ∀ ν b dir x,
      let e := s₀.presc ν b dir x
      (∀ he, (a.four n j hn e he).allowance ≤ (s₀.mesh ν b).allowance) ∧
      (∀ he, (a.five n j hn e he).allowance ≤ (s₀.mesh ν b).allowance)) :
    ∃ B, ∀ᶠ n in l₀, ∀ hn : a.rows.start j ≤ n, s₀.Fits hr B n hn := by
  classical
  have hl : ∀ ν, ∃ B, ∀ᶠ n in l₀, a.rows.len n j ν ≤ B :=
    fun ν => WindowCopies.bounded (len := fun n => a.len n j ν) (hlen ν)
  choose L hL using hl
  choose W hW using hw
  refine ⟨max (Finset.univ.sup L) (Finset.univ.sup fun ν => Finset.univ.sup (W ν)), ?_⟩
  have ht := eventually_all.mpr fun ν => eventually_all.mpr (hW ν)
  filter_upwards [eventually_all.mpr hL, ht, hf] with n hn hw hf
  intro hs ν
  refine ⟨(hn ν).trans (le_max_of_le_left (Finset.le_sup (f := L) (Finset.mem_univ ν))),
    fun b => ?_⟩
  obtain ⟨k, hk, he⟩ := hw ν b
  refine ⟨⟨k, hk.trans (le_max_of_le_right ?_), he⟩, fun dir x => ?_⟩
  · exact (Finset.le_sup (f := W ν) (Finset.mem_univ b)).trans
      (Finset.le_sup (f := fun ν => Finset.univ.sup (W ν)) (Finset.mem_univ ν))
  · let e := s₀.presc ν b dir x
    have h := hf hs ν b dir x
    by_cases he : e.test = .H
    · rw [a.rows.table_allowance_of_eq hr ⟨e, hs⟩ he]
      exact h.2 he
    · rw [a.rows.table_allowance_of_ne hr ⟨e, hs⟩ he]
      exact h.1 he
end WindowPrograms

variable {g : PricePlan r E B t w}

/-- The tables used to issue a priced list really are the prescribed
tables, with their original data at all centres. This supplies the
last premise of `retained_issued`. -/
def recipes (z : g.Catalogue L hv place pair he d) : (g.list z).Recipes :=
  fun i hi ha P C => {
    rows := (z i hi ha P C).rows
    loss := (z i hi ha P C).loss
    written := by
      let _ := place.valuation
      exact ⟨_, _, rfl⟩ }
end PricePlan
end
end SectionConjecture.LogBound.TorusLevels
