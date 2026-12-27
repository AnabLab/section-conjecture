import SectionConjecture.LogBound.TorusLevels.HProgram
import SectionConjecture.LogBound.MarkedCatalogue.LocalGates

/-!
# The local costs of the main block on the lead bank of the H program

Doubt 4b in #3672; part of #2130 (F7, the arc negative row), on the way to `gate_lists` (#2098,
F9/G9 at H).

Proof-InternalSpecialization §8 and Addendum Proposition 44. The main block at H is issued from
the lead bank of the H program (`OperandSheets.HProgram.lead`), so its variables, field, root
orders, depths and budget are those of the arc expansion. Its time axis and its error axes are
read off one embedding `ψ : Option Λ ↪ Pr.arc.L`: `ψ none` is the time axis and `ψ (some e)` is
the error axis of the ordinary slot `e`. This is the indexing of the actual root tuple `z'` of
`Interpolation.actual_pairing` (time `none`, ordinary slots `some e`). The errors of the local
costs are all the ordinary slots.

* `LeadNumbers`: the numbers of the arc expansion that the local costs need: a split of its
  budget into a moving part and a part of pure time steps (`ScalarGates.TimeCost`), with the
  slopes, depths and rates of `GateBlock.LocalCosts`.
* `LeadNumbers.costs`: the local costs of every block issued from the lead bank, with time
  `ψ none` and errors all the ordinary slots (`costs_time`, `costs_errors`).
* `SharedTime`: the shared axes into the common expansion and the time marking, the remaining
  inputs of `FiveData.receiver_at_roots`; `SharedTime.marking`, the marking `t₀ ^ m₀ = θ`.

Still to be supplied: the numbers of the actual instance (`LeadNumbers` and `SharedTime` for the
actual H program), on the cutoffs of each order.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.OperandSheets

open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux FullRows
open PadicSchanuel.LocalWeights Schanuel Schanuel.Presentation Schanuel.Pairing
open MarkedSystems HodgeBounds MarkedCharts MovingGates FourierGates TateSeeds SignedSamples
open OperandLetters Schanuel.ThermalPrice PlacementMean InternalSheets PriceRows CostedLists
open MarkedCatalogue PriceBounds Scales
open scoped Classical

attribute [local instance] Banks.finite Banks.field Banks.number Banks.ports
attribute [local instance] GateBlock.fintype GateBlock.field GateBlock.number

namespace HProgram

variable {D : Design} {h o n d : ℕ} [NeZero n] [NeZero d] (Pr : HProgram D h o n d)
  {Λ : Type} (ψ : Option Λ ↪ Pr.arc.L)
  {k : ℝ} {m b j : ℕ} (B : Band) (s g C₁ : ℝ)
  (c : Cutoffs k (Flags.Amplitude.dyadic m) b j) (p : Nat.Primes) (τ : qbar →+* ℂ_[p.val])

/-- **The numbers of the arc expansion for the local costs of the main block.** The budget of the
arc expansion splits into a moving part `u` and a part `w` of pure time steps. The moving part
has no order on the time axis or on any error axis `ψ (some e)` and no slope on the time axis.
Off the time axis both parts have slope at most `5 g` times the ordinary scale and every depth
is large. The part `w` costs `steps` pure time steps on `ψ none` (`ScalarGates.TimeCost`), and
the offsets of both parts are paid by the rates `G₁ + G₂ ≤ g`. -/
structure LeadNumbers where
  /-- The moving part of the budget. -/
  u : GrowthBudget Pr.arc.K Pr.arc.e
  /-- The part of pure time steps. -/
  w : GrowthBudget Pr.arc.K Pr.arc.e
  budget : Pr.arc.s = u.merge w
  regular : ∀ e, u.m (ψ (some e)) = 0
  stationary : u.m (ψ none) = 0
  zero : u.h p (τ.comp Pr.arc.ι) (ψ none) = 0
  growth : 1 ≤ g
  slopes : ∀ l, l ≠ ψ none → u.h p (τ.comp Pr.arc.ι) l + 1 ≤ 5 * g * ordinary B k
  depths : ∀ l, l ≠ ψ none → k ^ s ≤ Pr.arc.S l ∨ k ≤ 5 * g * Pr.arc.S l
  /-- The number of pure time steps. -/
  steps : ℝ
  nonneg : 0 ≤ steps
  small : 15 * steps ≤ k
  /-- The constant of the time steps. -/
  C : ℝ
  time : ScalarGates.TimeCost (p := p) (τ.comp Pr.arc.ι) (ψ none) (2 ^ c.taylor) steps C w
  /-- The rate of the moving part. -/
  G₁ : ℝ
  /-- The rate of the time steps. -/
  G₂ : ℝ
  rate : G₁ + G₂ ≤ g
  positive : 0 ≤ G₂
  offset : C ≤ G₂ * k
  moving : u.b p (τ.comp Pr.arc.ι) ≤ C₁ + G₁ *
    (2 ^ c.moving * ordinary B k + Real.log (2 * 2 ^ c.moving))

variable {Pr ψ B s g C₁ c p τ} {hk : 2 ≤ k} {M : ℝ} {E : Envelope}

/-- **The local costs of the main block on the lead bank** (F7). Every block issued from the lead
bank of the H program has the local costs of the numbers of the arc expansion, with time axis
`ψ none` and errors all the ordinary slots `ψ (some e)`. -/
def LeadNumbers.costs (x : Pr.LeadNumbers ψ B s g C₁ c p τ) (a : Pr.lead.Fits hk b j M E)
    {d₀ d' : ℕ} {Y : Type} (T : ProgramTerms d₀ d' Y) (ν : Request d₀ d') (y : Y)
    (t : LogBound.Test)
    (he : T.pair b j ν y t =
      ⟨D.α, D.pair.term (signal k j) false, D.pair.term (signal k j) true⟩) :
    (a.issue T ν y t he).block.LocalCosts B s g C₁ 0 c p τ :=
  GateBlock.LocalCosts.of_transport x.u x.w x.budget (ψ none) (Set.range (ψ ∘ some))
    (fun ⟨_, he⟩ => Option.some_ne_none _ (ψ.injective he)) (fun _ ⟨e, he⟩ => he ▸ x.regular e)
    x.stationary x.zero x.growth x.slopes x.depths x.nonneg x.small x.time x.rate x.positive
    x.offset x.moving

theorem LeadNumbers.costs_time (x : Pr.LeadNumbers ψ B s g C₁ c p τ)
    (a : Pr.lead.Fits hk b j M E) {d₀ d' : ℕ} {Y : Type} (T : ProgramTerms d₀ d' Y)
    (ν : Request d₀ d') (y : Y) (t : LogBound.Test)
    (he : T.pair b j ν y t =
      ⟨D.α, D.pair.term (signal k j) false, D.pair.term (signal k j) true⟩) :
    (x.costs a T ν y t he).time = ψ none := rfl

theorem LeadNumbers.costs_errors (x : Pr.LeadNumbers ψ B s g C₁ c p τ)
    (a : Pr.lead.Fits hk b j M E) {d₀ d' : ℕ} {Y : Type} (T : ProgramTerms d₀ d' Y)
    (ν : Request d₀ d') (y : Y) (t : LogBound.Test)
    (he : T.pair b j ν y t =
      ⟨D.α, D.pair.term (signal k j) false, D.pair.term (signal k j) true⟩) :
    (x.costs a T ν y t he).errors = Set.range (ψ ∘ some) := rfl

variable (Pr ψ) in
/-- **The shared axes and the time marking of the H program** (F7), in the form of the inputs
`axis`, `he`, `hS`, `hd`, `hlo`, `hhi` of `MarkedCatalogue.FiveData.receiver_at_roots`. The axes
of the arc expansion other than the time axis `ψ none` and the error axes `ψ (some e)` are the
shared axes of the lead gates. They map into the variables of the common expansion with the same
root orders and depths. The root order of the time axis is divisible by `m₀`, and its depth read
at the scale `K ^ α` marks the receiver time `θ` within the rate, strictly below `-log ‖θ‖`
(trperiod 978: `0 < c★ < -log ‖θ‖`; `MarkedCatalogue.exists_timeCharge`). -/
structure SharedTime {F : Type} [NormedField F] (m₀ : ℕ) (K α rate : ℝ) (θ : F) where
  /-- The shared axes in the common expansion. -/
  axis : {l : Pr.arc.L // l ∉ Set.range ψ} → Pr.common.L
  he : ∀ l, Pr.common.e (axis l) = Pr.arc.e l.1
  hS : ∀ l, Pr.common.S (axis l) = Pr.arc.S l.1
  hd : m₀ ∣ (Pr.arc.e (ψ none) : ℕ)
  hlo : Pr.arc.S (ψ none) / K ^ α < -Real.log ‖θ‖
  hhi : -Real.log ‖θ‖ ≤ Pr.arc.S (ψ none) / K ^ α + rate

omit [NeZero n] [NeZero d] in
/-- The lower time marking in the form of `hlo` of `receiver_at_roots`. -/
theorem SharedTime.hlo_le {F : Type} [NormedField F] {m₀ : ℕ} {K α rate : ℝ} {θ : F}
    (x : SharedTime Pr ψ m₀ K α rate θ) : Pr.arc.S (ψ none) / K ^ α ≤ -Real.log ‖θ‖ :=
  x.hlo.le

omit [NeZero n] [NeZero d] in
/-- The time marking at a time root: if `a` is a root of `θ` of the order of the time axis, then
`t₀ = a ^ (e / m₀)` is a root of `θ` of order `m₀` (`ht` and `hat` of `receiver_at_roots`). -/
theorem SharedTime.marking {F : Type} [NormedField F] {m₀ : ℕ} {K α rate : ℝ} {θ : F}
    (x : SharedTime Pr ψ m₀ K α rate θ) {a : F} (ha : a ^ (Pr.arc.e (ψ none) : ℕ) = θ) :
    (a ^ ((Pr.arc.e (ψ none) : ℕ) / m₀)) ^ m₀ = θ := by
  rw [← pow_mul, Nat.div_mul_cancel x.hd, ha]

end HProgram

end OperandSheets

end SectionConjecture.LogBound
