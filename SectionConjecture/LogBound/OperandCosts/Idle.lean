import SectionConjecture.LogBound.OperandCosts.Estimates

/-!
# An identity bank for unused calendar entries

Retain both instruction terms, the actual number of markings and
the original score margin. On unused days every gate can act on a
single unheated port, with no variables and a zero growth budget.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds VolumeComparison Puiseux
open Tensor Schanuel Schanuel.Presentation Schanuel.Pairing Schanuel.ThermalPrice
open PlacementMean FullRows OperandLetters InternalSheets
open PriceRows MarkedCatalogue CostedLists SignedSamples
open Scales PriceBounds OperandSheets OperandCosts
open scoped Classical

variable {D : Design} {h o m : ℕ} {k M : ℝ} {b j : ℕ} {E : Envelope}

attribute [local instance] Banks.finite Banks.field Banks.number Banks.ports

namespace OperandSheets.Banks

/-- A single wire with its site fixed at zero. -/
def idleWire : Scored.Bank Unit where
  W := Scored.Wire.atom 0 Unit
  sites := {0}
  anchor := ⟨0, Finset.mem_singleton_self _⟩
  cover := by
    intro z hz
    exact Finset.mem_singleton.mpr (Layout.supp_atom 0 Unit hz)

/-- The same two operands, with every unit and every permutation
acting by the identity on a single port. -/
def idle (D : Design) (h o : ℕ) : Banks D h o where
  L := Empty
  K := ℚ
  e := Empty.elim
  ι := algebraMap ℚ qbar
  S := Empty.elim
  s := 0
  slot := ⟨Empty.elim, fun x => x.elim⟩
  wind := Empty.elim
  shift := Empty.elim
  X _ := Unit
  B _ := idleWire
  row _ :=
    { placement := ⟨fun _ => 1, fun _ _ => 1⟩
      last := fun _ => 1
      present := ∅
      future := ∅
      disjoint := by simp }

/-- Every row still carries the scores and letters of its own
instruction. No extra heat or dimension allowance is needed. -/
theorem idle_fits (hk : 2 ≤ k) (b j : ℕ) (hh : 0 < h)
    (hl : (D.pair.letters : ℝ) + 2 ≤ E.F) (hr : D.pair.scoreBound + M ≤ E.F) :
    (idle D h o).Fits hk b j M E where
  pos := hh
  depth := fun l => Empty.elim l
  pit := by
    have hf : 0 ≤ E.F := zero_le_one.trans E.one
    have hs : 0 ≤ signal k j := (units hk b j).R_pos.le
    simpa [idle, GrowthBudget.pit, Puiseux.depth] using mul_nonneg hs hf
  letters := hl
  margin := hr
  heat := by
    intro i
    refine ⟨0, {0}, by rw [abs_zero]; exact (units hk b j).lam_pos.le,
      by simpa using E.one, ?_, ?_⟩
    · intro t ht
      rw [Finset.mem_singleton.mp ht, abs_zero]
      exact mul_nonneg (units hk b j).k_pos.le (zero_le_one.trans E.one)
    · simp [idle, idleWire]
  size := by
    refine ⟨0, ?_, fun _ => ⟨1, 1, ?_, ?_, ?_⟩⟩
    · simpa using (le_add_of_nonneg_left (Nat.cast_nonneg D.pair.letters)).trans hl
    · simp [idle]
      exact (Fintype.card_eq_one_iff.mpr ⟨(), fun _ => rfl⟩).le
    · simp
    · simp
      positivity
  paid _ := ⟨fun _ => GrowthBudget.carries_one _, fun _ => GrowthBudget.carries_one _⟩

variable {F a s g H C₁ C₂ : ℝ} {B : Band}
    {c : Cutoffs k (Flags.Amplitude.dyadic m) b j}

private theorem idle_parts (D : Design) (h o : ℕ)
    (hF : 0 ≤ F) (hk : 2 ≤ k) (hH : 0 ≤ H) (hg : 0 ≤ g)
    (h₁ : 0 ≤ C₁) (h₂ : 0 ≤ C₂) :
    Nonempty (Parts (idle D h o) F H g C₁ C₂ c) := by
  have hz : (0 : GrowthBudget ℚ (Empty.elim : Empty → ℕ+)).offset = 0 := by
    simp [GrowthBudget.offset]
  refine ⟨⟨0, 0, 0, ?_, ?_, hz.le.trans h₁, hz.le.trans h₂, ?_⟩⟩
  · have : IsEmpty (idle D h o).L := ⟨fun l => Empty.elim l⟩
    rw [Fintype.card_eq_zero, Nat.cast_zero]
    exact hF
  · simp only [GrowthBudget.merge_zero]
    rfl
  · refine hz.le.trans (add_nonneg (mul_nonneg hg (add_nonneg (by positivity) ?_))
      (mul_nonneg hg (by positivity)))
    exact Real.log_nonneg (one_le_mul_of_one_le_of_one_le (by norm_num)
      (one_le_pow₀ (by norm_num)))

/-- All slope requirements are vacuous on the empty list of axes. -/
theorem idle_common (hF : 0 ≤ F) (hk : 2 ≤ k) (hH : 0 ≤ H) (hg : 0 ≤ g)
    (h₁ : 0 ≤ C₁) (h₂ : 0 ≤ C₂) :
    Common (idle D h o) F H s g C₁ C₂ c := by
  obtain ⟨q⟩ := idle_parts (c := c) D h o hF hk hH hg h₁ h₂
  exact ⟨q, fun l => Empty.elim l⟩

theorem idle_lead (hF : 0 ≤ F) (hk : 2 ≤ k) (hg : 0 ≤ g)
    (h₁ : 0 ≤ C₁) (h₂ : 0 ≤ C₂) :
    OperandCosts.Lead (idle D h o) F B a s g C₁ C₂ c := by
  obtain ⟨q⟩ := idle_parts (c := c) D h o hF hk
    (zero_le_one.trans (ordinary_one B (one_le_two.trans hk))) hg h₁ h₂
  exact ⟨q, ∅, fun l => Empty.elim l, fun l => Empty.elim l⟩

end OperandSheets.Banks

namespace OperandSheets.Banks.Fits

/-- Equality of the underlying banks suffices after registration. -/
theorem registered_congr {hk : 2 ≤ k} {d₀ d : ℕ} {Y : Type}
    (T : Instructions d₀ d Y) (ν : Request d₀ d) (y : Y) (t : LogBound.Test)
    {A B : Banks (T.design b j ν y t) h o}
    (ha : A.Fits hk b j M E) (hb : B.Fits hk b j M E) (he : A = B) :
    ha.registered T ν y t = hb.registered T ν y t := by
  subst B
  rfl

end OperandSheets.Banks.Fits

namespace OperandCosts.Inside

/-- Keep the same budget and depths when dropping the two last gates. -/
def same (A : Banks D h o) : Inside A := ⟨A.S, A.s⟩

theorem paid_same {A : Banks D h o} {hk : 2 ≤ k} (ha : A.Fits hk b j M E) :
    (same A).Paid hk b j E :=
  ⟨ha.depth, ha.pit, fun l => (ha.paid l).motion⟩

theorem same_idle : (same (Banks.idle D h o)).banks = Banks.idle D h o := rfl

/-- Complete a missing entry without changing its row count. -/
def pick (z : Option (Σ A : Banks D h o, Inside A)) : Σ A : Banks D h o, Inside A :=
  z.getD ⟨Banks.idle D h o, same _⟩

/-- Use both fields of the chosen pair in the same dependent expression. -/
abbrev pickedBanks (z : Option (Σ A : Banks D h o, Inside A)) := (pick z).2.banks

theorem paid_pick {hk : 2 ≤ k} {z : Option (Σ A : Banks D h o, Inside A)}
    (main : (pick z).1.Fits hk b j M E)
    (inside : ∀ A, z = some A → A.2.Paid hk b j E) :
    (pick z).2.Paid hk b j E := by
  cases z with
  | none => exact paid_same main
  | some A => exact inside A rfl

end OperandCosts.Inside

namespace OperandCosts

variable {F a s g H C₁ C₂ C₃ C₄ : ℝ} {B : Band}
    {c : Cutoffs k (Flags.Amplitude.dyadic m) b j} {A : Banks D h o}

theorem Common.mono (u : Common A F H s g C₁ C₂ c)
    (h₁ : C₁ ≤ C₃) (h₂ : C₂ ≤ C₄) : Common A F H s g C₃ C₄ c := by
  obtain ⟨q, hq⟩ := u
  exact ⟨{ q with moving := q.moving.trans h₁, fixed := q.fixed.trans h₂ }, hq⟩

theorem Lead.mono (u : Lead A F B a s g C₁ C₂ c)
    (h₁ : C₁ ≤ C₃) (h₂ : C₂ ≤ C₄) : Lead A F B a s g C₃ C₄ c := by
  obtain ⟨q, time, hu, ht⟩ := u
  exact ⟨{ q with moving := q.moving.trans h₁, fixed := q.fixed.trans h₂ }, time, hu, ht⟩

end OperandCosts

end
end SectionConjecture.LogBound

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


/-- An optional choice on each raw day. The second component
is used only at H. It can be `Inside.same` at every other test. -/
abbrev Input :=
  ∀ n j, (g.issuedCounts P hi V T).start j ≤ n → ∀ ν y t, P.Label →
    Option (Σ A : Banks (T.design n j ν y t) ((g.issuedCounts P hi V T).len n j ν y)
      ((g.params i P).ordinary + (g.params i P).privateDim), Inside A)

variable {g P hi V T} (u : Input g P hi V T)

/-- Complete the table before striking either operand. The decision
to retain a bank can vary with the label, day, test and replica. -/
def fill : g.Placements P hi V T where
  main n j hn ν y t a := (Inside.pick (u n j hn ν y t a)).1
  inside n j hn ν y a := (Inside.pick (u n j hn ν y .H a)).2

variable {n j : ℕ} (hn : (g.issuedCounts P hi V T).start j ≤ n)
    {ν : Request (2 * f.π.a) d} {y : g.Active} {a : P.Label}

theorem fill_main {t : LogBound.Test} {A} (h : u n j hn ν y t a = some A) :
    (fill u).main n j hn ν y t a = A.1 := by
  simp only [fill, h]
  rfl

/-- The H pair is retained together, with no transport between
unrelated choices of coefficient field or slots. -/
theorem fill_inside {A} (h : u n j hn ν y .H a = some A) :
    ((fill u).inside n j hn ν y a).banks = A.2.banks := by
  change Inside.pickedBanks (u n j hn ν y .H a) = _
  rw [h]
  rfl

theorem fill_idle {t : LogBound.Test} (h : u n j hn ν y t a = none) :
    (fill u).main n j hn ν y t a = Banks.idle _ _ _ := by
  simp only [fill, h]
  rfl

/-- Both copies of H on an unused entry have exactly the same bank. -/
theorem fill_idle_inside (h : u n j hn ν y .H a = none) :
    ((fill u).inside n j hn ν y a).banks = (fill u).main n j hn ν y .H a := by
  change Inside.pickedBanks (u n j hn ν y .H a) = (Inside.pick (u n j hn ν y .H a)).1
  rw [h]
  rfl

/-- Global format bounds and prices only on the supplied banks
give every raw day a priced placement. -/
theorem fill_priced (letters : (T.limit : ℝ) + 2 ≤ g.env.F)
    (room : ∀ n j, (g.issuedCounts P hi V T).start j ≤ n → ∀ ν y t,
      (T.design n j ν y t).pair.scoreBound + g.cutoff < g.env.F)
    (main : ∀ n j hn ν y t a A, u n j hn ν y t a = some A →
      A.1.Fits (P.two w.w) n j g.cutoff g.env)
    (inside : ∀ n j hn ν y a A, u n j hn ν y .H a = some A →
      A.2.Paid (P.two w.w) n j g.env) : (fill u).Priced := by
  have hf : ∀ n j hn ν y t a,
      ((fill u).main n j hn ν y t a).Fits (P.two w.w) n j g.cutoff g.env := by
    intro n j hn ν y t a
    cases hu : u n j hn ν y t a with
    | some A =>
      rw [fill_main u hn hu]
      exact main n j hn ν y t a A hu
    | none =>
      rw [fill_idle u hn hu]
      exact Banks.idle_fits (P.two w.w) n j ((g.issuedCounts P hi V T).positive n j hn ν y)
        ((add_le_add_left (Nat.cast_le.mpr (T.bound n j ν y t)) 2).trans letters)
        (room n j hn ν y t).le
  refine ⟨room, hf, ?_⟩
  intro n j hn ν y a
  exact Inside.paid_pick (z := u n j hn ν y .H a) (hf n j hn ν y .H a) (inside n j hn ν y a)

/-- The eventual numerical estimates are needed on the selected
entries only. Empty axes have zero offsets and no slope requirements. -/
theorem fill_estimates (cost : Prices g i z T.limit)
    (common : ∀ j ν y t, t ≠ LogBound.Test.H → ∀ a : P.Label,
      ∃ C₁ C₂ : ℝ, ∀ᶠ n in atTop, ∀ hn A, u n j hn ν y t a = some A →
        Common A.1 g.env.F (commonHeight w.w P) y.1.exponent
          cost.growth C₁ C₂ (OperandPairs.orders hn y))
    (arc : ∀ j ν y (a : P.Label),
      ∃ C₁ C₂ : ℝ, ∀ᶠ n in atTop, ∀ hn A, u n j hn ν y .H a = some A →
        OperandCosts.Lead A.1 g.env.F r.window.toBand y.1.val.val.1 y.1.exponent
          cost.growth C₁ C₂ (OperandPairs.orders hn y) ∧
        Common A.2.banks g.env.F (commonHeight w.w P) y.1.exponent
          cost.growth C₁ C₂ (OperandPairs.orders hn y)) : (fill u).Estimates cost := by
  have hF := zero_le_one.trans g.env.one
  have hg := zero_le_one.trans cost.one
  have hH := zero_le_one.trans (one_le_commonHeight w.w P)
  constructor
  · intro j ν y t ht a
    obtain ⟨C₁, C₂, h⟩ := common j ν y t ht a
    refine ⟨max C₁ 0, max C₂ 0, ?_⟩
    filter_upwards [h] with n he hn
    cases hu : u n j hn ν y t a with
    | some A =>
      rw [fill_main u hn hu]
      exact (he hn A hu).mono (le_max_left ..) (le_max_left ..)
    | none =>
      rw [fill_idle u hn hu]
      exact Banks.idle_common hF (P.two w.w) hH hg (le_max_right ..) (le_max_right ..)
  · intro j ν y a
    obtain ⟨C₁, C₂, h⟩ := arc j ν y a
    refine ⟨max C₁ 0, max C₂ 0, ?_⟩
    filter_upwards [h] with n he hn
    cases hu : u n j hn ν y .H a with
    | some A =>
      obtain ⟨hl, hi⟩ := he hn A hu
      rw [fill_inside u hn hu, fill_main u hn hu]
      exact ⟨hl.mono (le_max_left ..) (le_max_left ..), hi.mono (le_max_left ..) (le_max_left ..)⟩
    | none =>
      rw [fill_idle_inside u hn hu, fill_idle u hn hu]
      exact ⟨Banks.idle_lead hF (P.two w.w) hg (le_max_right ..) (le_max_right ..),
        Banks.idle_common hF (P.two w.w) hH hg (le_max_right ..) (le_max_right ..)⟩

/-- On a missing H entry the two registered pairs are identical. -/
theorem fill_idle_pairs (q : (fill u).Priced) (cost : Prices g i z T.limit)
    (hu : u n j hn ν y .H a = none) :
    (q.pairs cost).main n j hn ν y .H a = (q.pairs cost).internal n j hn ν y a :=
  Banks.Fits.registered_congr T ν y .H (q.fits n j hn ν y .H a)
    ((q.inside n j hn ν y a).fits (q.fits n j hn ν y .H a))
    (fill_idle_inside u hn hu).symm

/-- Rounding, choosing either direction and striking the gate
preserve the equality of the two H lists on an unused day. -/
theorem fill_idle_arc (q : (fill u).Priced) (cost : Prices g i z T.limit)
    (e : (g.issuedCounts P hi V T).Key P j) (he : e.test = .H)
    (hu : ∀ a, u n j hn e.ν e.alt .H a = none) (W : ℝ) :
    let x := (q.pairs cost).packet.arc hn e he
    x.lead W = x.internal W := by
  rcases e with ⟨ν, t, y, x, dir⟩
  change t = .H at he
  subst t
  intro arc
  funext a
  let F (u₀ : g.PairAt P hi V (T.terms (one_lt_two.trans_le (P.two w.w))) n j ν y .H
      (q.margin n j)) :=
    (GateBlock.AtPrice.compile p (q.positive n j) u₀ dir).gates.marked
      g.allowance W (g.strike_bound P x)
  exact congrArg F (fill_idle_pairs u hn q cost (hu a))

end Placements
end PricePlan
end
end SectionConjecture.LogBound.TorusLevels
