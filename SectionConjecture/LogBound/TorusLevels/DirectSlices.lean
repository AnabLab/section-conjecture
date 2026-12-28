import SectionConjecture.LogBound.TorusLevels.DirectCommon
import SectionConjecture.LogBound.TorusLevels.PreparedTrace

/-!
# The trace slices of the two collected H banks

Doubt 13, input 3 of `make` (#2920): `PreparedPlan.DirectCommon.Slices`, trmean 190–268.
At every raw H key a single slice covers both readings at the prescribed price
(PacketBlocks 127–137). The H trace estimate gives such a cover with its own cost bound
`TraceBounds.ofControl zone hC hc E₀`, for a constant `E₀` of the key. The plan fixes its
trace bound `a.trace = TraceBounds.ofControl R hC hc Emax` before the list is known. A
larger cost bound is a weaker requirement on a slice, so one cover per key with `E₀ ≤ Emax`
gives the slices of the plan (`DirectCommon.slices_of_keys`).
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound

namespace InternalSheets

variable {g n : ℕ} {I : Type} [Fintype I] [MeasurableSpace I]
  {r : TraceRows.Region g} {K L R M M' : ℝ} {p : I → UnitAddTorus (Fin (2 * g))}
  {d : ScoredTrace.Readings (I × UnitAddTorus (Fin g)) n}

/-- A slice under a cost bound `M` is also a slice under every larger bound `M'`: the cost
enters a slice only through `3 * E + E ^ 3 ≤ M`. -/
def FibreSlice.mono (s : FibreSlice r K L R M p d) (h : M ≤ M') : FibreSlice r K L R M' p d :=
  { s with cost := s.cost.trans h }

end InternalSheets

namespace MarkedCatalogue.TraceBounds

variable {g : ℕ} (R : TraceRows.Region g) {C c₀ : ℝ} (hC : 0 < C) (hc : 0 < c₀)

/-- The cost bound of `ofControl` grows with the control constant, for nonnegative
constants. -/
theorem ofControl_cost_mono {E₀ E₁ : ℝ} (h₀ : 0 ≤ E₀) (h : E₀ ≤ E₁) :
    (ofControl R hC hc E₀).cost ≤ (ofControl R hC hc E₁).cost := by
  simp only [ofControl]
  have h₁ : E₀ ^ 3 ≤ E₁ ^ 3 := pow_le_pow_left₀ h₀ h 3
  exact max_le_max le_rfl (by linarith)

end MarkedCatalogue.TraceBounds

namespace TorusLevels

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

open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open MarkedDraws
attribute [local instance] Packet.ground Packet.tower

open MarkedCentres PriceRows Scales TorusCharts
attribute [local instance] Minors.field Minors.number Minors.finite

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
open Construction PriceRows.ProgramModes

variable {d : ℕ} {Y : Roof qbar Set.univ}

namespace PreparedPlan

open OperandLetters OperandSheets PricePlan OperandCosts SignedSamples
attribute [local instance] GateBlock.fintype GateBlock.field GateBlock.number

variable {U : Opens D} {w₁ : Working U} {z₀ : Regime} {a : PreparedPlan r E B t w₁ z₀}
  {U₁ : Type} [CommRing U₁] [IsDomain U₁] {lifts : ℕ+}
  {hi : a.plan.threshold ≤ i} {P : Packet r E D B U.W t i w₁.w.q}
  {c : a.DirectCommon U₁ lifts i hi P d}
  {Δ : Type} [Fintype Δ] {r₀ : ℕ} {charge : ℝ}
  {V₀ : IntermediateField ℚ qbar} [FiniteDimensional ℚ V₀]

namespace DirectCommon

set_option maxHeartbeats 400000 in
/-- **The trace slices from one cover per H key at its own cost.** The plan's trace bound
is `ofControl R hC hc Emax`. At every raw H key, both readings of the registered pairs have
one cover at the region and depths of that bound, at a cost `ofControl R hC hc E₀` with
`0 ≤ E₀ ≤ Emax`; the H trace estimate gives it with `E₀ = rowControl env.F (rowRate m₀ rate)`
(`MarkedCentres.priced_issued`). -/
theorem slices_of_keys (o : c.Ordinary) (h : c.HBlocks Δ r₀ charge V₀)
    {R : TraceRows.Region f.π.a} {C c₀ Emax : ℝ} (hC : 0 < C) (hc : 0 < c₀)
    (htr : a.trace = TraceBounds.ofControl R hC hc Emax)
    (key : ∀ n j (hn : c.counts.start j ≤ n) (e : c.counts.Key P j) (he : e.test = .H),
      let g := (pairs o h).packet.arc hn e he
      let W := (c.counts.price n j e.ν e.alt e.test : ℝ)
      ∃ E₀ : ℝ, 0 ≤ E₀ ∧ E₀ ≤ Emax ∧ ∃ slots,
        Covered (R := Y) (w := w₁.w) (g.lead W) (g.internal W) slots R
          (C * r.round.k i) (c₀ * (r.round.k i : ℝ) ^ e.alt.1.exponent)
          (TraceBounds.ofControl R hC hc E₀).cost) :
    Slices o h Y := by
  unfold Slices
  rw [htr]
  intro n j hn e he
  obtain ⟨E₀, h₀, hE, slots, hs⟩ := key n j hn e he
  refine ⟨slots, ?_⟩
  have hM := TraceBounds.ofControl_cost_mono R hC hc h₀ hE
  filter_upwards [hs] with x hx ha φ hφ
  exact (hx ha φ hφ).map fun s => s.mono hM

end DirectCommon

variable (Y) in
set_option maxHeartbeats 400000 in
/-- **One cover for the two H banks of a day.** Whatever the raw arc whose two gates are
compiled from the lead and the common bank of every label (in either order), and whatever
the price, both readings have one cover at the region and depths of the trace bound
`ofControl R hC hc Emax`, at a cost `ofControl R hC hc E₀` with `0 ≤ E₀ ≤ Emax`. The
statement does not mention the packet delay, so it can be chosen with the banks
(`MarkedCentres.priced_issued` gives it with `E₀ = rowControl env.F (rowRate m₀ rate)`). -/
def BanksCover {V : Calendars r.window.toBand a.plan.depth (r.round.k i) z₀}
    {T : Instructions (2 * f.π.a) d a.plan.Active} {η : ℝ} (hη : 0 < η) {n j : ℕ}
    {ν : Request (2 * f.π.a) d} {y : a.plan.Active}
    (lead inside : P.Label → a.plan.FittedAt P hi V T η n j ν y .H)
    (R : TraceRows.Region f.π.a) {C c₀ : ℝ} (hC : 0 < C) (hc : 0 < c₀) (Emax : ℝ) :
    Prop :=
  ∀ {q₁ A₁ : ℝ} (dir : Bool)
    (gates : ArcGates w₁.w P (a.plan.params i P) n j
      ((a.plan.issuedCounts P hi V T).len n j ν y) a.plan.cutoff q₁ A₁),
    (∀ ℓ, gates.first ℓ = (GateBlock.AtPrice.compile (M := a.plan.cutoff) p
      (Placements.fixedMargin_pos hη (P.two w₁.w) j) ((lead ℓ).2.price false) dir).gates) →
    (∀ ℓ, gates.second ℓ = (GateBlock.AtPrice.compile (M := a.plan.cutoff) p
      (Placements.fixedMargin_pos hη (P.two w₁.w) j) ((inside ℓ).2.price false) dir).gates) →
    ∀ price : ℝ, ∃ E₀ : ℝ, 0 ≤ E₀ ∧ E₀ ≤ Emax ∧ ∃ slots,
      Covered (R := Y) (w := w₁.w) (gates.lead price) (gates.internal price) slots R
        (C * r.round.k i) (c₀ * (r.round.k i : ℝ) ^ y.1.exponent)
        (TraceBounds.ofControl R hC hc E₀).cost

namespace DirectCommon

set_option maxHeartbeats 400000 in
/-- **The trace slices from one cover per day of the H banks.** If the two H banks of
every raw request and alternative have one cover (`BanksCover`), then so do the registered
pairs at every raw H key, whatever its strike and order. -/
theorem slices_of_banks (o : c.Ordinary) (h : c.HBlocks Δ r₀ charge V₀)
    {R : TraceRows.Region f.π.a} {C c₀ Emax : ℝ} (hC : 0 < C) (hc : 0 < c₀)
    (htr : a.trace = TraceBounds.ofControl R hC hc Emax)
    (cover : ∀ n j (hn : c.counts.start j ≤ n) ν y,
      BanksCover Y c.hη (h.lead n j hn ν y) (h.inside n j hn ν y) R hC hc Emax) :
    Slices o h Y := by
  refine slices_of_keys o h hC hc htr fun n j hn e he => ?_
  rcases e with ⟨ν, τ, y, ξ, dir⟩
  change τ = .H at he
  subst he
  exact cover n j hn ν y dir _ (fun _ => rfl) (fun _ => rfl) _

end DirectCommon
end PreparedPlan
end TorusLevels
end SectionConjecture.LogBound
