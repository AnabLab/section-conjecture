import SectionConjecture.LogBound.TorusSelection.GrowthCommon
import SectionConjecture.LogBound.TorusSelection.PrepareLists
import SectionConjecture.LogBound.CostedLists.PacketRates

/-!
# The stage threshold and the cost of each issued packet

Trchoice 34–107, 348–425. Choose the growth with the lower bounds
of the ordinary payments and the costs of H on the same table. Impose
the terminal test at the stage threshold alongside the caller's
geometric conditions. All later delays use the same spread and cost.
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

open PriceChange TourFormats.ScalarBills CatalogueLevels.PhysicalLayer

variable {s : SourceTerms} {t : ScalarFormats} {r : Quoted z s v}
    {bills : TourFormats.ScalarBills r.reservation t}

open JointPlan.Centres MarkedDraws CostedLists

attribute [local instance] ListTerms.finite ListTerms.tails PacketRates.finite

variable {T₀ : ℕ → ℝ} (books : ∀ j, Booked bills (T₀ j)) (w : ∀ j, Charges q j)
    (rates : ℕ → PacketRates)

namespace Charges

/-- Change the envelope only. In particular all charges are taken on
the original prescription, including its finite list of tails. -/
def withEnvelope {j : ℕ} (w₀ : Charges q j) (e₀ : Envelope) : Charges q j :=
  { w₀ with base := { w₀.base with env := e₀ } }

/-- The growth is fixed before the active set or spread. Picking the
five simultaneous entries fixes a cost before the later delay. -/
def OnPacket {j : ℕ} (w₀ : Charges q j) {T : ℝ} (m₀ : Booked bills T)
    (G₁ : ℕ → ℝ) (b₀ : PreparedPlan a.r q.E z.B q.t (q.w j) v.regime) : Prop :=
    ∀ (i : ℕ) (hi : b₀.plan.threshold ≤ i)
        (P : Packet a.r q.E q.D z.B (OrdinaryLevels.refineOpens q.Xp q.Hl (q.U₀ j)).W
          q.t i (q.w j).w.q)
        (U₁ : Type) [CommRing U₁] [IsDomain U₁]
        (lifts : ℕ+) (spread : SpreadFrames U₁ (2 * f.π.a) a.d b₀.plan.Active)
        (pick : Request (2 * f.π.a) a.d → b₀.plan.Active → Choices s.formats t)
        (_sel : ∀ ν y, spread.five ν y = m₀.templates (ν, pick ν y)),
        let T := (spread.generic.table lifts).prescription
        ∃ cost : Placements.Prices b₀.plan i v.regime T.limit,
        cost.growth = G₁ i ∧ ∀ delay : ℕ → ℕ,
        ∃ d : b₀.DirectCommon U₁ lifts i hi P a.d, d.spread = spread ∧ d.delay = delay ∧
          d.η = z.δ / 100 ∧ d.cost ≍ cost ∧ d.cost.growth = G₁ i ∧
          ∀ ν y j₀, let e₀ := m₀.entry ν (pick ν y) j₀
            e₀.plan.design e₀.pick = (d.spread.five ν y).reading j₀ ∧
            e₀.plan.T ≤ b₀.plan.env.F ∧
            8 * (((1 + 2 ^ e₀.plan.q) * (m₀.E + m₀.E) : ℕ) + 1 : ℝ) + 2 ≤ b₀.plan.env.F ∧
            10 * gateAllowance (bills.input e₀.index).moving +
              5 * gateAllowance (bills.input e₀.index).scalar + w₀.terminal ≤ b₀.plan.env.F

end Charges

omit [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] in
/-- Prepare all plans after the invoice lists are fixed. The lower
bounds and caller's conditions hold at every stage admitted by the
plan, before the packet and both operand thresholds. -/
theorem prepare_charges_at_format
    (terminal : ∀ j e₀, PacketRates.Terminal e₀ (rates j).ceiling)
    {D : Type*} (model : D) (r₀ : ℕ) (limits : WireLimits) (ε bound : ℝ) (Emax : ℕ → ℝ → ℝ)
    (hε : 0 < ε) (ok : ℕ → ℕ → Prop) (late : ∀ j, ∀ᶠ i in atTop, ok j i)
    (R : ℕ → TraceRows.Region f.π.a) {C c₀ : ℝ} (hC : 0 < C) (hc : 0 < c₀) :
    ∃ (env : ℕ → Envelope) (G₁ : ℕ → ℕ → ℝ)
      (b₀ : ∀ j, PreparedPlan a.r q.E z.B q.t (q.w j) v.regime),
      Tendsto (fun j => (b₀ j).plan.depth) atTop atTop ∧
      ∀ j, let w' := (w j).withEnvelope (env j)
           let t := w'.lists (books j)
           let n := Prescription.limit t.sizes
           let g := t.plan.base t.Λ v.regime (max j t.floor) n
           (w j).base.env.F ≤ (env j).F ∧
           (b₀ j).trace = MarkedCatalogue.TraceBounds.ofControl (R j) hC hc (Emax j (b₀ j).plan.env.F) ∧
           (∃ I C', (b₀ j).plan = (g.register t.Λ v.regime n).delayFor I C') ∧
           t.plan.Fits t.Λ v.regime (max j t.floor) n (b₀ j).plan ∧
           w'.OnPacket (books j) (G₁ j) (b₀ j) ∧
           ∃ A > (0 : ℝ), ∀ i, (b₀ j).plan.threshold ≤ i →
             let k : ℝ := a.r.round.k i
             ok j i ∧ (rates j).Paid k (G₁ j i) ∧ bound ≤ k ^ ε ∧
             (R j).Uniform a.r.window.toBand k C c₀ A ∧
             ∀ α σ, a.r.window.admits α σ → (R j).ContainsBoth (C * k) (c₀ * k ^ σ) := by
  choose env G₁ large one exact₀ sums issue using fun j =>
    (w j).common (books j) (rates j).coefficient (rates j).power
  let w' := fun j => (w j).withEnvelope (env j)
  let F := fun j =>
    let T := (w' j).lists (books j)
    (T.plan.base T.Λ v.regime (max j T.floor) (Prescription.limit T.sizes)).env.F
  let data₀ := bookedPrices model books w' r₀ limits ε bound (fun j => Emax j (F j))
  have hk : Tendsto (fun i => (a.r.round.k i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp a.r.round.increasing.tendsto_atTop
  have ready (j) : ∀ᶠ i in atTop, ok j i ∧ (rates j).Paid (a.r.round.k i) (G₁ j i) := by
    filter_upwards [late j, hk.eventually_ge_atTop 1,
      hk.eventually ((rates j).paid (env j) (terminal j _))] with i hi h₁ paid
    refine ⟨hi, paid _ (one j i) ?_ (sums j i h₁)⟩
    rw [exact₀ j i h₁]
    exact le_of_eq (by ring)
  obtain ⟨b₀, grows, use₀⟩ := data₀.prepare hε _ ready R hC hc
  refine ⟨env, G₁, b₀, grows, fun j => ?_⟩
  obtain ⟨trace, eq, fit, A, ha, rest⟩ := use₀ j
  refine ⟨large j, ?_, eq, fit, issue j (b₀ j) eq, A, ha, fun i hi => ?_⟩
  · rw [fit.fixed]
    exact trace
  exact ⟨(rest i hi).1.1, (rest i hi).1.2, (rest i hi).2⟩

omit [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] in
/-- Constant trace bounds are a specialization of the format-dependent choice. -/
theorem prepare_charges
    (terminal : ∀ j e₀, PacketRates.Terminal e₀ (rates j).ceiling)
    {D : Type*} (model : D) (r₀ : ℕ) (limits : WireLimits) (ε bound : ℝ) (Emax : ℕ → ℝ)
    (hε : 0 < ε) (ok : ℕ → ℕ → Prop) (late : ∀ j, ∀ᶠ i in atTop, ok j i)
    (R : ℕ → TraceRows.Region f.π.a) {C c₀ : ℝ} (hC : 0 < C) (hc : 0 < c₀) :
    ∃ (env : ℕ → Envelope) (G₁ : ℕ → ℕ → ℝ)
      (b₀ : ∀ j, PreparedPlan a.r q.E z.B q.t (q.w j) v.regime),
      Tendsto (fun j => (b₀ j).plan.depth) atTop atTop ∧
      ∀ j, let w' := (w j).withEnvelope (env j)
           let t := w'.lists (books j)
           let n := Prescription.limit t.sizes
           let g := t.plan.base t.Λ v.regime (max j t.floor) n
           (w j).base.env.F ≤ (env j).F ∧
           (b₀ j).trace = MarkedCatalogue.TraceBounds.ofControl (R j) hC hc (Emax j) ∧
           (∃ I C', (b₀ j).plan = (g.register t.Λ v.regime n).delayFor I C') ∧
           t.plan.Fits t.Λ v.regime (max j t.floor) n (b₀ j).plan ∧
           w'.OnPacket (books j) (G₁ j) (b₀ j) ∧
           ∃ A > (0 : ℝ), ∀ i, (b₀ j).plan.threshold ≤ i →
             let k : ℝ := a.r.round.k i
             ok j i ∧ (rates j).Paid k (G₁ j i) ∧ bound ≤ k ^ ε ∧
             (R j).Uniform a.r.window.toBand k C c₀ A ∧
             ∀ α σ, a.r.window.admits α σ → (R j).ContainsBoth (C * k) (c₀ * k ^ σ) :=
  prepare_charges_at_format books w rates terminal model r₀ limits ε bound
    (fun j _ => Emax j) hε ok late R hC hc

end Coverage
end
end SectionConjecture.LogBound.TorusSelection
