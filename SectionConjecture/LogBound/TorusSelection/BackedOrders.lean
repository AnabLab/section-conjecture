import SectionConjecture.LogBound.TorusSelection.BackedSeat
import SectionConjecture.LogBound.TorusSelection.PaidRecords

/-!
# Use the actual ordinary program for every reading of the trial

The receipt at a scale carries both the registration and the test of the
realized gates. One selection from this receipt precedes the choice of
receiver. Trchoice 348–425 and trsync 100–176.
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

open TorusExpansion TorusSamples
open OAI.NumberTheory.Transcendence.Arith
open Marking AGp.Mark JointPlan PeriodBoxes Sampling
open TraceCharts
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open Polynomial MarkedCentres
open TorusCharts MarkedCharts LevelTorsors LegendreBlock
open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily Transport
open LocalSplitting Receiver Receiver.Pullback
attribute [local instance] PairPatch.ring PairPatch.alg
variable {nᵣ Nᵣ : ℕ} {Vᵣ : Universal (Projection.Geometry.target f.π.toProjector) nᵣ}
  {Uᵣ : ScalarOpen Vᵣ.family}
  {Kᵣ Lᵣ : Type} [Field Kᵣ] [Field Lᵣ] [Algebra (MvPolynomial (Fin nᵣ) Uᵣ.C.R) Kᵣ]
  [Algebra Kᵣ Lᵣ] {Bᵣ : TorusCharts.Centre Uᵣ Nᵣ Kᵣ Lᵣ}
  {ϑ : Type} {Jᵣ Iᵣ Hᵣ : ϑ → Type} {Dᵣ : ∀ t, Bᵣ.Paths (Jᵣ t) (Iᵣ t) (Hᵣ t)}
  {σᵣ : k →+* ℂ} {sᵣ : Vᵣ.family.Normalized l.T} {ιᵣ : Type} {zᵣ : ιᵣ → l.T.R}

variable {Λ : Type}
open MarkedDraws AffinePackets.Graph.Extensions TorusExpansion.Interpolation
attribute [local instance] Packet.ground Packet.tower

variable [NumberField f.π.F] [Algebra f.π.F ℂ] {z : LocalAt u}
  {r : (Centre.Paths.jointPaths Dᵣ).OnCover sᵣ zᵣ σᵣ} {C : ArcChart l (fun g : e.Y => g.val)}
  {Ls : SeedLines r} {F : Ls.Frames Λ} {Menus : SeedMenus (e := e) r}
  [Fintype ϑ] [Nonempty ϑ] [∀ t, Fintype (Jᵣ t)] [∀ t, DecidableEq (Jᵣ t)]
  [Module.Finite (Localization.Away r.P.d) (r.P.Cover Bᵣ.ring)]
  [Module.Free (Localization.Away r.P.d) (r.P.Cover Bᵣ.ring)] [Nontrivial (r.P.Cover Bᵣ.ring)]
  [IsDomain Bᵣ.ring] [Algebra.Etale (Localization.Away r.P.d) (r.P.Cover Bᵣ.ring)]

attribute [local instance] TraceCharts.SpreadSheets.domain
open SeedEstimates PricePlan OperandLetters PriceChange TourFormats.ScalarBills
open CatalogueLevels.PhysicalLayer JointPlan.Centres MarkedDraws CostedLists




attribute [local instance] SeedRules.finite
attribute [local instance] Tangent.Edge.current
open PreparedPlan PreparedPlan.DirectCommon
open OrdinaryReceipt

namespace OrdinaryReceipt

open PreparedPlan PreparedPlan.DirectCommon Filter
open PriceChange CatalogueLevels Construction ProductDisks PassiveWindows
open Schanuel Presentation CAT Circuit Seating Arena SeedCompilation
open TorusExpansion.Interpolation

variable {q : WorkingAt z} {v : BudgetAt z}
    (menu : PriceMenu q) (floor : menu.scalar.Z → ℝ) (probe : ℕ)
    (ξc : r.P.Cover Bᵣ.ring →+* ℂ) (lifts : ℕ+)
    (m₀ : ModelCert r C Ls F Menus (SeedFrames.bottomProduct F.frames 1).val q)

local notation "cap₀" => JointPlan.Frame.sourceCap u.shape u.band.width a.r.window.lambda₀ z.t₀
local notation "acc₀" => ProductDisks.Book.accuracy
  (PassiveWindows.allowance (z.δ / 100) cap₀ / 4 / 2) (5 * Request.count (2 * f.π.a) a.d)

variable {menu floor probe ξc lifts m₀}
    {c : PriceCert v (SourceTerms.of_frames z menu.frames 6) menu.scalar}
    {d : PriceInputs q c}
    (test : PhysicalTest menu floor probe lifts m₀ v)
    (fund : menu.Funded floor probe d)
    {j : ℕ} {b : PreparedPlan a.r q.E z.B q.t (q.w j) v.regime}
    {i : ℕ} {hi : b.plan.threshold ≤ i}
    {P : Packet a.r q.E q.D z.B (OrdinaryLevels.refineOpens q.Xp q.Hl (q.U₀ j)).W
      q.t i (q.w j).w.q}

    (Ce : ∀ lab : P.Label, MarkedCentres.Centre P lab q.Hl)
    (pts : SeedPoints Ls m₀.site.patch m₀.site.right m₀.site.Y a.r P Ce m₀.site.R₀'
      m₀.site.ε m₀.site.δ' F.frames (fun _ => 1) (fun _ => le_rfl)
      (SeedFrames.bottomProduct F.frames 1).val)
    (dc : b.DirectCommon (SpreadSheets.Base (r.P.fromSpread Bᵣ.ring)) lifts i hi P a.d)

set_option maxHeartbeats 400000 in
/-- The package is the one at the prescribed square scale. It carries
the two invoices and the physical realization of exactly these entries. -/
def BackedOrder (ξ : r.P.Cover Bᵣ.ring →+* ℂ)
    {κ : ℝ} (pack : dc.CompositePacket (compositeSeeds Ls F d) κ c.quote.reservation.J acc₀) : Prop :=
  ∃ w : ℕ, ∃ h : κ = ((w ^ 2 : ℕ) : ℝ),
    let current := (h ▸ pack : dc.CompositePacket (compositeSeeds Ls F d) ((w ^ 2 : ℕ) : ℝ)
      c.quote.reservation.J acc₀)
    WithBills m₀ d ξ Ce pts menu.frames c.quote.reservation
      (fun ν y _ _ _ => (d.pick j b.plan i hi P ν y).1.1) fund.large fund.holeBound
      current.entries c.bills (fun ν y => (d.pick j b.plan i hi P ν y).1.2) ∧
    test d fund Ce pts dc w current

variable {Ce pts dc}

set_option maxHeartbeats 400000 in
/-- Read a single funded receipt at the requested scale. The price,
plan and physical test are reindexed by the same equality. -/
theorem backed_at_scale {o : dc.Ordinary} (g : dc.Origin o)
    (seat : OrdinarySeat m₀.site (SourceTerms.of_frames z menu.frames 6) P)
    (record : backedSeat menu floor probe ξc lifts m₀ test d j b i hi P seat dc o g)
    (κ : ℝ) (hk : κ = (a.r.round.k i : ℝ)) :
    ∃ u : dc.CompositePacket (compositeSeeds Ls F d) κ c.quote.reservation.J acc₀,
      u.entries.actual = g.actual ∧ Nonempty u.entries.Planned ∧
      BackedOrder test fund seat.Ce seat.pts dc ξc u := by
  obtain ⟨_, c', d', hc, hd, _, w, p, actual, _, bills, use⟩ := record
  have ec := eq_of_heq hc
  subst c'
  have ed := eq_of_heq hd
  subst d'
  have eq := hk.trans p.entries.scale.symm
  clear hk
  subst κ
  exact ⟨p, actual, ⟨bills.2.1.choose⟩, w, rfl, bills, use⟩

end OrdinaryReceipt

namespace SeedRules

variable (R : SeedRules r C Ls F Menus) {q : WorkingAt z} {v : BudgetAt z}
    {menu : PriceMenu q} {floor : menu.scalar.Z → ℝ} {probe : ℕ}
    {m₀ : ModelCert r C Ls F Menus (SeedFrames.bottomProduct F.frames 1).val q}
    {c : PriceCert v (SourceTerms.of_frames z menu.frames 6) menu.scalar}
    {d : PriceInputs q c} {hin : R.inputs m₀ d}
    (test : PhysicalTest menu floor probe R.lifts m₀ v)
    (fund : menu.Funded floor probe d)
    (D : R.Draws m₀ d hin)

set_option maxHeartbeats 400000 in
/-- The common tail and the actual programs on this very draw of
the order book. -/
def KeepsPhysical (orders : R.FixedOrders m₀ d D) : Prop :=
  R.Receipts menu.frames m₀ d fund.large fund.holeBound D ∧
  ∀ j i hi hw P Ce κ hk,
    BackedOrder test fund Ce (D.points j i hi P Ce) (D.packet j i hi hw P Ce).common R.ξc
      (orders.onSchedule.packet j i hi hw P Ce κ hk)

set_option maxHeartbeats 400000 in
/-- The selected entries carry their original program, comparison
and test. The bank equality is only used after selection. -/
theorem fixed_physical (rule : R.ordOk m₀ d =
    backedSeat menu floor probe R.ξc R.lifts m₀ test d) :
    ∃ orders : R.FixedOrders m₀ d D, R.KeepsPhysical test fund D orders := by
  have recs : R.Receipts menu.frames m₀ d fund.large fund.holeBound D := by
    intro j i hi hw P Ce
    let row := D.packet j i hi hw P Ce
    have applied := congrArg (fun policy => policy j (D.b j) i hi P
      ⟨R.pages m₀, ⟨R.terms m₀ d hin⟩, Ce, D.points j i hi P Ce⟩
      row.common row.ordinary row.origin) rule
    have h := applied.mp row.ordOk.down
    have seated :=  backedSeat.atSeat menu floor probe R.ξc R.lifts m₀ test d j _ i hi P _ _ _ _ h
    obtain ⟨pages, c', d', hc, hd, _, received⟩ := seated
    have ec := eq_of_heq hc
    subst c'
    have ed := eq_of_heq hd
    subst d'
    exact received
  suffices h : ∃ orders : R.FixedOrders m₀ d D, ∀ j i hi hw P Ce κ hk,
      BackedOrder test fund Ce (D.points j i hi P Ce) (D.packet j i hi hw P Ce).common R.ξc
        (orders.onSchedule.packet j i hi hw P Ce κ hk) by
    obtain ⟨p, h⟩ := h
    exact ⟨p, recs, h⟩
  apply fixed_with_seats (D := D) (seated := fun j i hi hw P Ce _ _ packet =>
    BackedOrder test fund Ce (D.points j i hi P Ce) (D.packet j i hi hw P Ce).common R.ξc packet)
  intro j i hi hw P Ce
  let row := D.packet j i hi hw P Ce
  have applied := congrArg (fun policy => policy j (D.b j) i hi P
    ⟨R.pages m₀, ⟨R.terms m₀ d hin⟩, Ce, D.points j i hi P Ce⟩
    row.common row.ordinary row.origin) rule
  have h := applied.mp row.ordOk.down
  obtain ⟨p, same, plan, read⟩ := backed_at_scale test fund _ _ h _ rfl
  exact ⟨p.reserved, p.entries, same, plan, read⟩

end SeedRules
end Coverage
end
end SectionConjecture.LogBound.TorusSelection
