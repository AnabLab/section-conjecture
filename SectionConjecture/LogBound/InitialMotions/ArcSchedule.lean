import SectionConjecture.LogBound.InitialMotions.ArcQuote
import SectionConjecture.LogBound.PriceChange.ArcLayout

/-!
# Replaying the quoted label at the issued register

At each mark the charged table is the one giving the readings and the
recorded units. The common quote is chosen before passing from the mode
register of the schedule to the actual register. Trcal 194–258, 449–468.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.Coding.SmallColumns.Table

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux PeriodBounds Arith
open PadicSchanuel Encoding EncodingParameters OutputJets Groups
open Scales PriceBounds JointPlan.Centres FactorialColumns Equations.Jet
open Components Polynomials Brackets MovingGates.Radial RegisterMatch MarkedWindows
open ShutterMonomials ShutterRoots ShutterPairs ScalarGates FullRows
open ShutterRoots.Marking (archSlot)
open PriceChange.TerminalBudget (axes rampPrice)
open scoped Classical


open Polylogarithm TorusActions TorusCovariance InitialMotions PriceChange.TerminalBudget
open OAI.AlgebraicGeometry.ZilberPink HodgeBounds CostedLists
open MarkedSystems PuiseuxBounds MovingGates Transport Adapter SeedEstimates
open TorusLevels.PreparedPlan.DirectCommon.IssuedBelts ScalarSteps

variable {K L : Type} [Field K] [NumberField K] [Fintype L] [eqL : DecidableEq L]

namespace ReplayArc

variable {k : ℝ} {mesh : L → ℕ+} {clk : L} {φ : K →+* qbar}
    {X : ℕ → ℕ → Type} {extra : ℕ} {term : LabelTerms}
    (d : ReplayArc k mesh clk φ X extra term)

open Schanuel Presentation Circuit HodgeBounds.DiagramBounds PriceChange

attribute [local instance] Run.fin Run.dec

variable [∀ r i, Fintype (X r i)] [∀ r i, DecidableEq (X r i)]
    {κ : ℝ} {N : ℕ} (orders : SharedOrders κ N) (r i : ℕ)

/-- The precise endpoint and step conditions on a used port. -/
def PortRead (p : Port L K .arch) : ArcMatrices orders r i extra (X r i) → Prop :=
  d.A.ArcAt (e := mesh) (l := d.left) (r := d.right) d.U (d.action r i)
    orders r i d.P d.f d.rate d.hk d.hj p d.hβ d.order clk d.timeExponent

variable {d} {ramp₀ regular : GrowthBudget K mesh}

set_option maxHeartbeats 400000 in
/-- Use the reference estimate for each actual gate on this calendar. -/
def charged (h : d.Priced (Calendar.width orders r i) ramp₀ regular) :
    ArcPieces orders r i extra ramp₀ regular (d.PortRead orders r i) :=
  d.A.chargedArc (e := mesh) (l := d.left) (r := d.right) d.U (d.action r i)
    orders r i d.P d.f d.rate d.hk d.hj d.hβ d.order clk d.timeExponent φ d.distinct
    d.rootL d.rootR d.based d.freeL d.freeR d.bill d.nz d.hθ d.clock h.1 h.2

set_option maxHeartbeats 400000 in
/-- The price proof recovers the steps stored before choosing a port. -/
theorem reads (h : d.Priced (Calendar.width orders r i) ramp₀ regular)
    (p : Port L K .arch) (raw : ArcMatrices orders r i extra (X r i))
    (hp : d.PortRead orders r i p raw) :
    ∀ a, (d.steps orders r i a).Reads p (raw a) :=
  (charged orders r i h).read p raw hp

-- The invoice uses the classical equality test for the two axis
-- indicators. The issued chart may carry its own equality test.
private theorem actual_price {n k₀ : ℕ} {H₀ H : ℝ} {pool : Pool}
    (bill : TerminalEstimate term k₀ H₀ H pool K mesh clk n) :
    bill.price = (rampPrice (2 ^ n) bill.x bill.y bill.l₀ term.N bill.u).merge
      (bill.regular.dilate (Fintype.card (term.tariff.shape term.plan).Q)) := by
  have e : eqL = Classical.typeDecidableEq L := Subsingleton.elim _ _
  subst eqL
  rfl

set_option maxHeartbeats 400000 in
/-- The same estimate pays every ordinal on the replica. The last
comparison is to the steps of the original table at that ordinal. -/
theorem units_at_label {I : Type} {arcs : I → ReplayArc k mesh clk φ X extra term}
    {k₀ : ℕ} {H₀ H : ℝ} {pool : Pool} {mode : Reg ℕ}
    (common : CommonWith arcs (fun d => d.Quote k₀ H₀ H pool))
    (layout : mode = issuedModes orders r extra)
    (count : Fintype.card (term.tariff.shape term.plan).Q = extra)
    {n : ℕ} (width : Calendar.width orders r i = 2 ^ n) :
    ∃ (bill : TerminalEstimate term k₀ H₀ H pool K mesh clk n)
      (units : I → Air L K (mode i × X r i)),
      (∀ a, bill.price.Carries (units a)) ∧
      (∀ a, HEq (units a) (Schedule.fromPieces orders r i ((arcs a).steps orders r i)).unit) ∧
      ∀ a p raw, (arcs a).PortRead orders r i p raw →
        ∀ b, ((arcs a).steps orders r i b).Reads p (raw b) := by
  obtain ⟨bill, all⟩ := priced_at_label common n
  let cost := rampPrice (2 ^ n) bill.x bill.y bill.l₀ term.N bill.u
  have each (a : I) : (arcs a).Priced (Calendar.width orders r i) cost bill.regular := by
    rw [width]
    exact all a
  obtain ⟨units, paid, same⟩ := ArcPieces.on_layout
    (fun a => charged orders r i (each a)) layout count
  refine ⟨bill, units, ?_, same, fun a => reads orders r i (each a)⟩
  rw [actual_price bill]
  exact paid

end ReplayArc
end
end SectionConjecture.LogBound.Coding.SmallColumns.Table
