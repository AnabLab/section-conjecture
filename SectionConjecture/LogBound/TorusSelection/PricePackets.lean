import SectionConjecture.LogBound.TorusSelection.GateTasks
import SectionConjecture.LogBound.TorusLevels.ReserveSource
import SectionConjecture.LogBound.TorusLevels.CommonCutoff

/-!
# A single reservation for the issued packets

Trwindow 34–49 and trchoice 371–425. The full source determines the cap.
The strip may use the reserved count and depth, and the inner bound may
use the strip. After that choice each open fixes the templates, tails
and bounds that must serve every packet at this depth.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusSelection

noncomputable section

open SAV IntermediateField Filter Topology
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV Marking AffinePackets Fibres SmallDivision
open Counterexample.Coordinates.Prepared

attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra.IsAlgebraic ℚ k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {l : o.Charts f.π.toProjector}

open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open Counterexample.Original.Charts
open AV.Local Vertical.Coefficients RowAssembly
open Counterexample Counterexample.Coordinates
open MarkedSelection TorusCharts MarkedTransfer Vertical Division

namespace Coverage

open TorusLevels OAI.NumberTheory.Transcendence.Groups
open scoped Classical

variable {e : Setup l}

variable {a : StageAt e} {u : RegisterAt a}
variable [NumberField f.π.F] [Algebra f.π.F ℂ] {z : LocalAt u}
variable {q : WorkingAt z} {v : BudgetAt z}

open SeedEstimates PricePlan OperandLetters

/-- The finite geometric data fixed before taking the two lower bounds.
The inner bound is allowed to depend on the chosen strip. -/
structure SourceTerms where
  formats : TourFormats
  L : ℝ
  length : ℕ → ℝ → ℝ
  inner : ℕ → ℝ → ℝ → ℝ

/-- The cap, the seats and the two positive constants come from a single
reservation. Substituting `exact_budget` identifies the regimes by reduction. -/
structure Quoted (z : LocalAt u) (s : SourceTerms) (v : BudgetAt z) where
  reservation : s.formats.Reservation (2 * f.π.a) a.d a.r.window.toBand z.hδ
    (JointPlan.Frame.sourceCap_nonneg (S := u.shape) (width := u.band.width)
      (t := z.t₀) (ε := a.r.window.lambda₀)) s.L
  exact_budget : v = ⟨_, reservation.span, reservation.cusp, le_rfl, reservation.hl, reservation.hc⟩
  strip : s.length reservation.count reservation.J ≤ reservation.span
  inner : s.inner reservation.count reservation.J reservation.span ≤ reservation.cusp
  depth : ℕ
  positive : 1 ≤ depth
  grid : PhysicalPrograms.GridDepth depth
  space : ((depth + 3 : ℕ) : ℝ) ≤ reservation.cusp
  exponents : 1 - a.r.window.δ / 2 ≤ v.regime.βmax

/-- The prescription for one working open before any packet or delay.
The original tails remain indexed by τ. -/
structure ListTerms (q : WorkingAt z) (j : ℕ) where
  τ : Type
  [tails : Finite τ]
  base : Prescription a.r q.E z.B q.t (q.w j) τ
  Λ : Type
  [finite : Finite Λ]
  templates : Λ → Five
  K : ℝ
  floor : ℕ

attribute [local instance] ListTerms.tails ListTerms.finite

def ListTerms.plan {j : ℕ} (v : ListTerms q j) :=
  (Prescription.withReadings v.templates v.base z.hδ v.K).reserve v.templates

def ListTerms.sizes {j : ℕ} (v : ListTerms q j) := Prescription.sizes v.templates

open OAI.NumberTheory.Transcendence.PeriodBounds

namespace ListTerms
variable {j : ℕ} (t : ListTerms q j) (v : BudgetAt z)

omit [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] [NumberField f.π.F] in
/-- The two numerical payments used by the direct packet and the
common estimate for the live trials. The original watch set, angle
counts and order survive receipt of the trace delay. -/
theorem packet {b : PreparedPlan a.r q.E z.B q.t (q.w j) v.regime}
    (issued : let n := Prescription.limit t.sizes
      let g := t.plan.base t.Λ v.regime (max j t.floor) n
      ∃ I C, b.plan = (g.register t.Λ v.regime n).delayFor I C)
    (P : Prescriptions (2 * f.π.a) a.d b.plan.Active) (delay : ℕ → ℕ)
    (sel : ∀ ν y, ∃ l, P.five ν y = t.templates l)
    {i : ℕ} (hk : 1 < (a.r.round.k i : ℝ))
    {G : ℝ} (one : 1 ≤ G)
    (growth : 5 * G ≤ t.base.env.C * (1 + Real.log (a.r.round.k i)) ^ t.base.env.degree) :
    let tail := Prescription.readingTail t.templates z.δ t.K
    b.plan.order = t.base.order ∧ b.plan.watch = t.base.watch ∧
    b.plan.angles = t.base.angles ∧ t.base.delay ≤ b.plan.threshold ∧
    b.plan.error = (z.δ / 100) ^ 2 / 12 ∧
    tail.start ≤ b.plan.cutoff ∧ tail.bound b.plan.cutoff ^ 2 ≤ 2 * b.plan.error ∧
    b.plan.ScoreRoom (P.instructions delay) (z.δ / 100) ∧
    ∃ c : Placements.Prices b.plan i v.regime P.limit, c.growth = G := by
  intro tail
  obtain ⟨I, C, eq⟩ := issued
  have h : t.plan.Fits t.Λ v.regime (max j t.floor) (Prescription.limit t.sizes) b.plan := by
    rw [eq]
    exact Prescription.fits_delayFor ..
  have data := Prescription.fits_readings (templates := t.templates) (q := t.base)
    (hδ := z.hδ) (K := t.K) h (P.instructions delay) (fun _ _ => sel)
  have cost := Prescription.packet_prices (templates := t.templates) (q := t.base)
    (hδ := z.hδ) (K := t.K) h P delay sel hk one growth
  refine ⟨?_, ?_, ?_, ?_, data.2.1, data.2.2.2.1, data.2.2.2.2.1, cost⟩
  · exact congrArg (fun p => p.order) eq
  · exact congrArg (fun p => p.watch) eq
  · exact congrArg (fun p => p.angles) eq
  · rw [eq]
    exact (le_max_left _ I).trans (le_max_right _ _)

end ListTerms

/-- The dyadic time order in DirectSetup is 2 ^ r₀. The algebraic
scaling and arc input are already fixed by the site in the model. -/
structure PacketTerms (q : WorkingAt z) where
  r₀ : ℕ
  limits : WireLimits
  ε : ℝ
  bound : ℝ
  lists : ∀ j, ListTerms q j
  Emax : ℕ → ℝ

/-- The packet constructor receives all the choices made by the budget
step. The extra predicate can refer to the particular witnesses selected
at the earlier stages. -/
structure PriceData (q : WorkingAt z) (v : BudgetAt z) (M : Type*) where
  model : M
  source : SourceTerms
  quote : Quoted z source v
  terms : PacketTerms q

omit [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] [NumberField f.π.F] [Algebra f.π.F ℂ] in
theorem source_terms (s : SourceTerms) (z : LocalAt u) :
    ∃ v : BudgetAt z, Nonempty (Quoted z s v) := by
  obtain ⟨_, _, c, hc, grid, r, length, inner, space, _, _, exponents, _⟩ :=
    s.formats.reserve_source u.shape u.band.width a.r.window.toBand z.t₀ (2 * f.π.a)
      a.d z.hδ s.L s.length s.inner
  exact ⟨⟨_, r.span, r.cusp, le_rfl, r.hl, r.hc⟩,
    ⟨r, rfl, length, inner, c, hc, grid, space, exponents⟩⟩

omit [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] [NumberField f.π.F] in
/-- First realize the numerical reservation, then take its finite menu
and prescription. Neither stage refers to a successful sample. -/
theorem price_data {M : Type*} (m : M) {ok : ∀ v : BudgetAt z, PriceData q v M → Prop}
    (s : SourceTerms)
    (menus : ∀ (v : BudgetAt z) (r : Quoted z s v), ∃ t, ok v ⟨m, s, r, t⟩) :
    ∃ v, ∃ w : PriceData q v M, ok v w := by
  obtain ⟨v, ⟨r⟩⟩ := source_terms s z
  obtain ⟨t, h⟩ := menus v r
  exact ⟨v, ⟨m, s, r, t⟩, h⟩

end Coverage
end
end SectionConjecture.LogBound.TorusSelection
