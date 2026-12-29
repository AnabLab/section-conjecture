import SectionConjecture.LogBound.InitialMotions.ArcOrdinals

/-!
# Quote the entire label at its actual Taylor order

Trcal 194–258. The price depends on the reference table and its point
powers. The regular price on the reference covers each permitted choice
of marked functions at that same label.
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

variable {K L : Type} [Field K] [NumberField K] [Fintype L] [DecidableEq L]

namespace ReplayArc

variable {k : ℝ} {mesh : L → ℕ+} {clk : L} {φ : K →+* qbar}
    {X : ℕ → ℕ → Type} {extra : ℕ} {term : LabelTerms}
    (d : ReplayArc k mesh clk φ X extra term)

variable (k₀ : ℕ) (H₀ H : ℝ) (pool : Pool)

set_option maxHeartbeats 400000 in
/-- The numerical bounds at the reference that feed the arc invoice.
The tariff and the ambient coefficient field are fixed before the
Taylor order and before the replica. -/
structure Quote : Prop where
  lower : 2 ≤ k
  scale : k = (k₀ : ℝ)
  order : Real.log (2 ^ d.power : ℕ) ≤ k
  depth : Real.log (mesh d.left : ℕ) ≤ k
  time : Real.log (mesh clk : ℕ) ≤ k
  point : ∀ i, Arith.height ((d.U.coeff d.P i) ^ (2 ^ d.power)) ≤ k
  major : 1 ≤ H
  meshRate : 0 ≤ term.tariff.table.rates.mesh
  meshOrder : Real.log (2 ^ d.power : ℕ) ≤ term.tariff.table.rates.mesh * H
  mx : Real.log (mesh d.left : ℕ) ≤ term.tariff.table.rates.mesh * H₀
  my : Real.log (mesh d.right : ℕ) ≤ term.tariff.table.rates.mesh * H₀
  nonneg : 0 ≤ d.Bρ
  motion : ∑ z, d.Bρ z ≤ term.tariff.motion k₀ term.plan
  clock : ∀ wa, term.tariff.ArcBound k₀ pool term.inv wa → d.Bρ clk ≤ Emb.mean qbar wa.val
  coord : ∀ i, PhysicalRatios.common d.V d.B k d.R i *
    (2 * Arith.height (rampValues (d.ι d.q.β) (d.ι d.θ) (multiplier d.p ⌊ramp d.B k⌋₊ ^ d.m)
      (code d.B true d.R d.R k) true (fun v => d.P v ^ (2 ^ d.power)) i) + 1) ≤ (4 + d.R : ℝ) * H

variable {d k₀ H₀ H pool}

set_option maxHeartbeats 400000 in
/-- The reference pays all its allowed root markings with one choice
of bill at the indicated length. -/
theorem Quote.covers (q : d.Quote k₀ H₀ H pool) (n : ℕ) :
    ∃ bill : TerminalEstimate term k₀ H₀ H pool K mesh clk n,
      bill.regular.m ≤ axes mesh d.left clk (1 + 3 * (2 ^ n)) ∧
      d.Covers (2 ^ n) (rampPrice (2 ^ n) bill.x bill.y bill.l₀ term.N bill.u) bill.regular := by
  let tariff := d.A.arcTerms term.tariff term.plan term.inv d.power
  have quoted := d.A.arc_invoice d.U d.P d.f d.rate term.tariff term.plan term.inv
    pool d.left d.right clk d.hj n d.shape d.rampOrder q.lower q.scale d.nz d.hβ d.hθ
    d.rootL d.rootR d.timeExponent d.clock d.separate.1 d.separate.2
    q.order q.depth q.time q.point q.major q.meshRate q.meshOrder q.mx q.my
    q.nonneg q.motion q.clock (fun v => d.P v ^ (2 ^ d.power)) (fun _ => rfl) q.coord
  obtain ⟨bill, hx, hy, hj, hu, ax, fare⟩ := quoted
  have ready : ∃ b : TerminalEstimate tariff k₀ H₀ H pool K mesh clk n,
      b.regular.m ≤ axes mesh d.left clk (1 + 3 * (2 ^ n)) ∧
      d.Covers (2 ^ n) (rampPrice (2 ^ n) b.x b.y b.l₀ tariff.N b.u) b.regular := by
    refine ⟨bill, ax, ?_, fun h => fare h.U h.P h.f h.nz h.same⟩
    change _ = rampPrice (2 ^ n) bill.x bill.y bill.l₀ (2 ^ d.power) bill.u
    rw [hx, hy, hj, hu]
  have e : tariff = term := d.terms.symm
  rw [e] at ready
  exact ready

set_option maxHeartbeats 400000 in
/-- Choose the bill once for the whole list, with no nonemptiness
requirement on the ordinal type. -/
theorem priced_at_label {I : Type} {arcs : I → ReplayArc k mesh clk φ X extra term}
    (common : CommonWith arcs (fun d => d.Quote k₀ H₀ H pool)) (n : ℕ) :
    ∃ bill : TerminalEstimate term k₀ H₀ H pool K mesh clk n,
      ∀ i, (arcs i).Priced (2 ^ n)
        (rampPrice (2 ^ n) bill.x bill.y bill.l₀ term.N bill.u) bill.regular := by
  obtain ⟨d, q, m, hm⟩ := common
  obtain ⟨bill, _, cover⟩ := q.covers n
  refine ⟨bill, fun i => ?_⟩
  rw [hm i]
  exact cover.priced (m i)

end ReplayArc
end
end SectionConjecture.LogBound.Coding.SmallColumns.Table
