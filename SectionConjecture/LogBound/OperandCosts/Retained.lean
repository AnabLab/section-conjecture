import SectionConjecture.LogBound.OperandCosts.IdleCover

/-!
# Complete the physical frames on the original calendar

Keep a whole frame at each occupied address. The support may depend on
the replica. Intersecting the finitely many requirements in a frame
before placing it gives the raw estimates on every occupied address.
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

variable (hi : g.threshold ≤ i) {z : Regime}
  (V : Calendars r.window.toBand g.depth (r.round.k i) z)
  (T : OperandLetters.Instructions (2 * f.π.a) d g.Active)

open SignedSamples OperandSheets OperandCosts
attribute [local instance] GateBlock.fintype GateBlock.field GateBlock.number

namespace Placements



section Selection

variable {X : ℕ → Type*} (τ : ℕ → ℕ) (S : Set ℕ) (a : ∀ l ∈ S, X (τ l))

/-- Choose one sample above the day, retaining its original dependent type. -/
private def onDay (n : ℕ) : Option (X n) := by
  classical
  exact if h : ∃ l ∈ S, τ l = n then
      some (h.choose_spec.2 ▸ a h.choose h.choose_spec.1)
    else none

private theorem onDay_active {n : ℕ} (h : ∃ l ∈ S, τ l = n) :
    ∃ (l : ℕ) (hl : l ∈ S), τ l = n ∧ onDay τ S a (τ l) = some (a l hl) := by
  classical
  have transfer (l : ℕ) (hl : l ∈ S) (e : τ l = n)
      (he : onDay τ S a n = some (e ▸ a l hl : X n)) :
      onDay τ S a (τ l) = some (a l hl) := by
    subst n
    exact he
  exact ⟨h.choose, h.choose_spec.1, h.choose_spec.2,
    transfer _ _ h.choose_spec.2 (dite_eq_left h)⟩

end Selection

/-- A single day's choices for one replica, containing both banks at H. -/
abbrev Frame (n j : ℕ) :=
  (g.issuedCounts P hi V T).start j ≤ n → ∀ ν y t, P.Label →
    Σ A : Banks (T.design n j ν y t) ((g.issuedCounts P hi V T).len n j ν y)
      ((g.params i P).ordinary + (g.params i P).privateDim), Inside A

variable {g P hi V T} {τ : ℕ → ℕ} {S : ℕ → Set ℕ}
  (v : ∀ j l, l ∈ S j → Frame g P hi V T (τ l) j)

/-- Use the same representative above the raw day for the entire frame. -/
def retained : Input g P hi V T :=
  fun n j hn ν y t a =>
    (onDay (X := fun m => Frame g P hi V T m j) τ (S j) (v j) n).map
      fun b => b hn ν y t a

/-- Simultaneous agreement on all labels and both banks. -/
def Agrees (u : Input g P hi V T) (j l : ℕ) (hl : l ∈ S j) : Prop :=
  ∀ hn ν y t a, u (τ l) j hn ν y t a = some (v j l hl hn ν y t a)

private theorem represented {n j : ℕ} (h : ∃ l ∈ S j, τ l = n) :
    ∃ (l : ℕ) (hl : l ∈ S j), τ l = n ∧ Agrees v (retained v) j l hl := by
  obtain ⟨l, hl, e, ha⟩ :=
    onDay_active (X := fun m => Frame g P hi V T m j) τ (S j) (v j) h
  refine ⟨l, hl, e, ?_⟩
  intro hn ν y t a
  simp only [retained, ha, Option.map_some]

/-- Any occupied entry identifies a witness for its entire frame.
This direction also holds when the raw clock has repetitions. -/
theorem retained_active {n j : ℕ} (hn : (g.issuedCounts P hi V T).start j ≤ n)
    {ν y t a A} (h : retained v n j hn ν y t a = some A) :
    ∃ (l : ℕ) (hl : l ∈ S j), τ l = n ∧ Agrees v (retained v) j l hl := by
  classical
  by_cases hs : ∃ l ∈ S j, τ l = n
  · exact represented v hs
  simp only [retained, onDay, dite_eq_right hs, Option.map_none, reduceCtorEq] at h

/-- A strictly increasing thinning preserves the actual samples. It
suffices that the clock be injective on the support of this replica. -/
theorem retained_agrees {j l : ℕ} (ht : Set.InjOn τ (S j)) (hl : l ∈ S j) :
    Agrees v (retained v) j l hl := by
  obtain ⟨l', hl', e, h⟩ := represented v (j := j) (n := τ l) ⟨l, hl, rfl⟩
  obtain rfl := ht hl' hl e
  exact h

theorem retained_eventually {u : Ultrafilter ℕ} (ht : StrictMono τ)
    (j : ℕ) (hs : S j ∈ u) :
    ∀ᶠ l in u, ∃ hl : l ∈ S j, Agrees v (retained v) j l hl :=
  (show ∀ᶠ l in u, l ∈ S j from hs).mono fun _ hl =>
    ⟨hl, retained_agrees v ht.injective.injOn hl⟩

variable (g P hi V T)

/-- Prices and the order estimates at a single occupied entry. Only
the H test requires the internal bank. -/
structure Checked (cost : Prices g i z T.limit) (n j : ℕ)
    (hn : (g.issuedCounts P hi V T).start j ≤ n) (ν : Request (2 * f.π.a) d)
    (y : g.Active) (t : LogBound.Test)
    (A : Σ A : Banks (T.design n j ν y t) ((g.issuedCounts P hi V T).len n j ν y)
      ((g.params i P).ordinary + (g.params i P).privateDim), Inside A) (C₁ C₂ : ℝ) : Prop where
  main : A.1.Fits (P.two w.w) n j g.cutoff g.env
  inside : t = .H → A.2.Paid (P.two w.w) n j g.env
  common : t ≠ .H → Common A.1 g.env.F (commonHeight w.w P) y.1.exponent
    cost.growth C₁ C₂ (OperandPairs.orders hn y)
  arc : t = .H → OperandCosts.Lead A.1 g.env.F r.window.toBand y.1.val.val.1 y.1.exponent
    cost.growth C₁ C₂ (OperandPairs.orders hn y) ∧
    Common A.2.banks g.env.F (commonHeight w.w P) y.1.exponent
      cost.growth C₁ C₂ (OperandPairs.orders hn y)

variable {g P hi V T} (cost : Prices g i z T.limit)

/-- The active entries come from simultaneous physical frames, and
every replica retains its original frames on the given ultrafilter. -/
structure Realizes (u : Input g P hi V T) (μ : Ultrafilter ℕ) : Prop where
  active : ∀ n j hn ν y t a A, u n j hn ν y t a = some A →
    ∃ (l : ℕ) (hl : l ∈ S j), τ l = n ∧ Agrees v u j l hl
  along : ∀ j, ∀ᶠ l in μ, ∃ hl : l ∈ S j, Agrees v u j l hl

set_option maxHeartbeats 400000 in
/-- Intersect the conditions separately for each replica. The price
bounds and the estimates on the resulting support hold everywhere.
The completion gives raw tail estimates, with the same two constants
up to increasing them to zero on unused days. -/
theorem restrict_frames [Finite P.Label] {μ : Ultrafilter ℕ} (ht : StrictMono τ)
    (hs : ∀ j, S j ∈ μ)
    (letters : (T.limit : ℝ) + 2 ≤ g.env.F)
    (room : ∀ n j, (g.issuedCounts P hi V T).start j ≤ n → ∀ ν y t,
      (T.design n j ν y t).pair.scoreBound + g.cutoff < g.env.F)
    (ok : ∀ j ν y t a, ∃ C₁ C₂ : ℝ, ∀ᶠ l in μ, ∀ (hl : l ∈ S j) hn,
      Checked g P hi V T cost (τ l) j hn ν y t (v j l hl hn ν y t a) C₁ C₂) :
    ∃ u : Input g P hi V T, Realizes v u μ ∧ (fill u).Priced ∧ (fill u).Estimates cost := by
  choose C₁ C₂ h using ok
  let R (j : ℕ) := {l | l ∈ S j ∧ ∀ ν y t a (hl : l ∈ S j) hn,
    Checked g P hi V T cost (τ l) j hn ν y t (v j l hl hn ν y t a)
      (C₁ j ν y t a) (C₂ j ν y t a)}
  have hR (j : ℕ) : R j ∈ μ := by
    exact (show ∀ᶠ l in μ, l ∈ S j from hs j).and (eventually_all.mpr fun ν =>
      eventually_all.mpr fun y => eventually_all.mpr fun t =>
        eventually_all.mpr fun a => h j ν y t a)
  let b (j l : ℕ) (hl : l ∈ R j) : Frame g P hi V T (τ l) j := v j l hl.1
  let u := retained (S := R) b
  have good : ∀ n j hn ν y t a A, u n j hn ν y t a = some A →
      Checked g P hi V T cost n j hn ν y t A (C₁ j ν y t a) (C₂ j ν y t a) := by
    intro n j hn ν y t a A ha
    obtain ⟨l, hl, rfl, he⟩ := retained_active b hn ha
    obtain rfl := Option.some.inj ((he hn ν y t a).symm.trans ha)
    exact hl.2 ν y t a hl.1 hn
  refine ⟨u, ⟨?_, ?_⟩, fill_priced u letters room ?_ ?_, fill_estimates u cost ?_ ?_⟩
  · intro n j hn ν y t a A ha
    obtain ⟨l, hl, e, he⟩ := retained_active b hn ha
    exact ⟨l, hl.1, e, he⟩
  · intro j
    filter_upwards [retained_eventually b ht j (hR j)] with l hl
    obtain ⟨hl, he⟩ := hl
    exact ⟨hl.1, he⟩
  · exact fun n j hn ν y t a A ha => (good n j hn ν y t a A ha).main
  · exact fun n j hn ν y a A ha => (good n j hn ν y .H a A ha).inside rfl
  · intro j ν y t ht' a
    exact ⟨C₁ j ν y t a, C₂ j ν y t a, .of_forall fun n hn A ha =>
      (good n j hn ν y t a A ha).common ht'⟩
  · intro j ν y a
    exact ⟨C₁ j ν y .H a, C₂ j ν y .H a, .of_forall fun n hn A ha =>
      (good n j hn ν y .H a A ha).arc rfl⟩

open InternalSheets PeriodBoxes

variable {v} {u : Input g P hi V T} {μ : Ultrafilter ℕ}

/-- Both banks are the actual samples on the same retained days.
The starting threshold can be imposed after the support is chosen. -/
theorem Realizes.eventually (h : Realizes v u μ) (ht : Tendsto τ μ atTop) (j : ℕ) :
    ∀ᶠ l in μ, ∃ (hl : l ∈ S j) (hn : (g.issuedCounts P hi V T).start j ≤ τ l),
      (∀ ν y t a, (fill u).main (τ l) j hn ν y t a = (v j l hl hn ν y t a).1) ∧
      (∀ ν y a, ((fill u).inside (τ l) j hn ν y a).banks = (v j l hl hn ν y .H a).2.banks) := by
  filter_upwards [h.along j, ht.eventually_ge_atTop ((g.issuedCounts P hi V T).start j)]
    with l hl hn
  obtain ⟨hl, he⟩ := hl
  exact ⟨hl, hn, fun ν y t a => fill_main u hn (he hn ν y t a),
    fun ν y a => fill_inside u hn (he hn ν y .H a)⟩

/-- A geometric cover need only be produced for actual frames that
agree simultaneously with all the entries of the completed placement. -/
theorem Realizes.covers (h : Realizes v u μ)
    (q : (fill u).Priced)
    {ι : Type} [Fintype ι] (D₀ : Divisors f.π.A f.π.a ι)
    (slots : TraceRows.Slots (g.params i P) f.π.a)
    (hU : w.U ⊆ TraceRows.good D₀.M) {b₀ : TraceBounds f.π.a}
    (hreg : b₀.region = (D₀.sections w.w.c).region)
    (hr : ∀ a σ, r.window.admits a σ →
      b₀.region.ContainsBoth (b₀.upper * r.round.k i) (b₀.lower * (r.round.k i : ℝ) ^ σ))
    {m₀ : ℕ} {N A : ℝ} (hm : T.limit ≤ m₀) (hN : (m₀ : ℝ) + 2 ≤ N) (hA : g.env.F ≤ A)
    (hcost : let b := rowControl N (rowRate m₀ A)
             3 * b + b ^ 3 ≤ b₀.cost)
    (active : ∀ j l (hl : l ∈ S j), Agrees v u j l hl →
      ∀ (hn : (g.issuedCounts P hi V T).start j ≤ τ l)
      (e : (g.issuedCounts P hi V T).Key P j) (he : e.test = .H),
      let arc := (q.pairs cost).packet.arc hn e he
      let W := ((g.issuedCounts P hi V T).price (τ l) j e.ν e.alt e.test : ℝ)
      ∃ slots : TraceRows.Slots (g.params i P) f.π.a, Covered (w := w.w) (R := Y)
        (arc.lead W) (arc.internal W) slots b₀.region (b₀.upper * r.round.k i)
          (b₀.lower * (r.round.k i : ℝ) ^ e.alt.1.exponent) b₀.cost) :
    (q.pairs cost).packet.Covers Y b₀ := by
  refine fill_covers u q cost D₀ slots hU hreg hr hm hN hA hcost ?_
  rintro n j hn e he ⟨a, A, ha⟩
  obtain ⟨l, hl, rfl, hmatch⟩ := h.active n j hn _ _ _ a A ha
  exact active j l hl hmatch hn e he

end Placements
end PricePlan
end
end SectionConjecture.LogBound.TorusLevels
