import SectionConjecture.LogBound.TorusSelection.PacketOrders
import SectionConjecture.LogBound.TraceCharts.OrderedSeat
import SectionConjecture.LogBound.TraceCharts.OrderedSheets
import SectionConjecture.LogBound.TorusLevels.SeatedEntries
import SectionConjecture.LogBound.TorusLevels.EntriesCommon
import SectionConjecture.LogBound.TorusSelection.PanelRun
import SectionConjecture.LogBound.TorusSelection.BudgetRoom

/-!
# Each ordinary seat on its ordered joint sheet

Trmark 188–220, 370–395, trchoice 348–425 and trcal 82–94.
The ordinal belongs to the table issued before the draw. Use the
centre of the actual packet and the lift pairing of its receipt.
Keep the same ticket through the seat record and the bank, including
the registration at full precision before any reduction to the bin.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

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

variable {st : SourceTerms} {tf : ScalarFormats} {q : WorkingAt z}
    {v : BudgetAt z} {cert : PriceCert v st tf}
    (m₀ : ModelCert r C Ls F Menus (SeedFrames.bottomProduct F.frames 1).val q)
    (ins : PriceInputs q cert)

open PreparedPlan PreparedPlan.DirectCommon

open TorusExpansion.Interpolation PriceChange.RoleSlots SeedLines SeedLines.AtOrder
open MovingGates SeedEstimates.ArchSlice VolumeComparison Puiseux
open HodgeBounds.FourierGates
attribute [local instance] JointPlan.Centres.fibreFintype
attribute [local instance] JointPlan.Centres.LiftPairing.fibreNonempty

open PriceChange CatalogueLevels Construction ProductDisks PassiveWindows
open Schanuel Presentation CAT Circuit Seating Arena SeedCompilation
attribute [local instance] Tangent.Edge.current
local instance ordinaryBookDigit : Digit := ⟨2, Nat.prime_two⟩
local instance ordinaryBookArena : Arena.Facts := Arena.Facts.holds

namespace OrdinaryReceipt

variable (ξc : r.P.Cover Bᵣ.ring →+* ℂ)
    {j : ℕ} {pl : PreparedPlan a.r q.E z.B q.t (q.w j) v.regime}
    {i : ℕ} {hi : pl.plan.threshold ≤ i}
    {P : Packet a.r q.E q.D z.B (OrdinaryLevels.refineOpens q.Xp q.Hl (q.U₀ j)).W
      q.t i (q.w j).w.q}
    (Ce : ∀ l : P.Label, MarkedCentres.Centre P l q.Hl)
    (pts : SeedPoints Ls m₀.site.patch m₀.site.right m₀.site.Y a.r P Ce m₀.site.R₀'
      m₀.site.ε m₀.site.δ' F.frames (fun _ => 1) (fun _ => le_rfl)
      (SeedFrames.bottomProduct F.frames 1).val)
    {lifts : ℕ+}
    (dc : pl.DirectCommon (SpreadSheets.Base (r.P.fromSpread Bᵣ.ring)) lifts i hi P a.d)

local notation "levels₁" => (fun _ : ϑ => ins.top i)
set_option quotPrecheck false in
local notation "order₁" => (Ls.family F.frames).orderUpTo (ins.top i)
local notation "dvd₁" =>
  Ls.dvd_orderUpTo F.frames levels₁ (top := ins.top i) (fun _ => le_rfl)

variable (Fp : FramePages) {hr dr : ℕ} {bb : Scales.Band} {δ₀ Bc₀ L₀ : ℝ}
    {hδ₀ : 0 < δ₀} {hB₀ : 0 ≤ Bc₀}
    (res : Fp.formats.Reservation hr dr bb hδ₀ hB₀ L₀)
    (tag : Request (2 * f.π.a) a.d → pl.plan.Active → ∀ τ : LogBound.Test,
      τ ≠ LogBound.Test.H → P.Label → Fp.Z)
    {N : ℕ} {det : Fp.Z → ℕ} (large : ∀ z b, Fp.N z b ≤ N ∧ Fp.bound z b ≤ det z)
    (hmax : ℕ)

local notation "acc₀" => Book.accuracy (PassiveWindows.allowance (δ₀ / 100) Bc₀ / 4 / 2)
  (5 * Request.count hr dr)
set_option quotPrecheck false in
local notation "res₀" ws:max =>
  (Request (2 * f.π.a) a.d → pl.plan.Active → ∀ τ : LogBound.Test,
    τ ≠ LogBound.Test.H → P.Label → EntryPrograms ((ws ^ 2 : ℕ) : ℝ) res.J acc₀ → Prop)

variable {dc} {ws : ℕ} {reserved : (Request (2 * f.π.a) a.d → pl.plan.Active → ∀ τ : LogBound.Test,
    τ ≠ LogBound.Test.H → P.Label → EntryPrograms ((ws ^ 2 : ℕ) : ℝ) res.J
      (Book.accuracy (PassiveWindows.allowance (δ₀ / 100) Bc₀ / 4 / 2)
        (5 * Request.count hr dr)) → Prop)}
    (x₀ : dc.IssuedEntries ((ws ^ 2 : ℕ) : ℝ) res.J
      (Book.accuracy (PassiveWindows.allowance (δ₀ / 100) Bc₀ / 4 / 2)
        (5 * Request.count hr dr)) F.frames
      (fun _ _ _ => ins.top i) reserved)

set_option maxHeartbeats 400000 in
/-- All offered alternatives use the recorded sheet at the selected
centre. One count comparison serves the four ordinary tests, preserving
the ordinal even when two marks have the same tag. -/
def OnOrders : Prop :=
  ∀ (ν : Request (2 * f.π.a) a.d) (y : pl.plan.Active) (lab : P.Label),
    let ord := HReading.marksRight (pl := pl) (hi := hi) (rq := ν)
      (alt := y) m₀ ins ξc Ce pts lab
    ∃ h : (dc.table.marks 0 ν y : ℕ) = ord.marks,
    ∀ (τ : LogBound.Test) (hτ : τ ≠ .H) (l₁ : Fin (dc.table.marks 0 ν y)),
      Nonempty (Ls.OrderedSeat F.frames levels₁ order₁ dvd₁
        ((Ce lab).ext.toQ.comp (ord.marked (Fin.cast h l₁)).2.toRingHom)
        Fp res (tag ν y τ hτ lab) (large _) hmax (x₀.registered ν y τ hτ lab l₁))

set_option maxHeartbeats 400000 in
/-- Keep the actual plan, reference position and costs used in the
extension. Each ordinary test selects its own position on the same
main plan before the number of windows is chosen. -/
def OnMenu : Prop :=
  ∃ planned : x₀.Planned, ∀ n j₀ hn ν y τ hτ lab,
    let p := planned n j₀ hn ν y τ hτ lab
    let e₁ := (ins.books j).entry ν (ins.pick j pl.plan i hi P ν y) τ
    HEq p.costs e₁.widths ∧ HEq p.plan e₁.plan ∧ HEq p.pick e₁.pick

variable {scalar : ScalarFormats} (invoice : TourFormats.ScalarBills res scalar)
    (scalarTag : Request (2 * f.π.a) a.d → pl.plan.Active → scalar.Z)

set_option maxHeartbeats 400000 in
/-- The two invoices and the sign of each probe are recorded with the
same orders, before the schedule supplies a measured branch. -/
def WithBills : Prop :=
  OnOrders m₀ ins ξc Ce pts Fp res tag large hmax x₀ ∧
  OnMenu ins Fp res x₀ ∧
  ∀ ν y τ hτ lab, ∃ bills : DayBills (x₀.reading ν y τ hτ lab).occ invoice,
    bills.bill = (tag ν y τ hτ lab, scalarTag ν y)

variable {o₀ : dc.Ordinary} (g : dc.Origin o₀)

set_option maxHeartbeats 400000 in
/-- The ordinary bank predicate for an issued packet. Choose entries
once, retaining their extension plans, their actual seats and the
receipt on the label and ordinal of each test. The chosen offsets
pay the common estimates for these very banks on the tail. -/
def Recorded : Prop :=
  ∃ (w : ℕ) (reserves : res₀ w)
    (entries : dc.IssuedEntries ((w ^ 2 : ℕ) : ℝ) res.J acc₀ F.frames
      (fun _ _ => levels₁) reserves),
    entries.actual = g.actual ∧ dc.CommonOnTail g.actual g.offsets ∧
      WithBills m₀ ins ξc Ce pts Fp res tag large hmax entries invoice scalarTag

set_option maxHeartbeats 400000 in
/-- The common estimates on the registered origin are available at all
requests before the choice of a day. -/
theorem Recorded.common (h : Recorded m₀ ins ξc Ce pts Fp res tag large hmax invoice scalarTag g) :
    dc.CommonOnTail g.actual g.offsets := by
  obtain ⟨_, _, _, _, tail, _⟩ := h
  exact tail

set_option maxHeartbeats 400000 in
/-- At the reserved frame menu the ordinary moving tag is the first
coordinate of the main pair. Its selector sees only the plan, packet,
request and alternative. In particular an inverse ordinal in a bank
cannot change this seat format. -/
def AtMenu (P₀ : FramePages.{0}) {t₀ : ScalarFormats}
    {cert₀ : PriceCert v (SourceTerms.of_frames z P₀ 6) t₀}
    (cost : PriceInputs q cert₀)
    {N₀ : ℕ} {det₀ : P₀.Z → ℕ}
    (fits : ∀ z b, P₀.N z b ≤ N₀ ∧ P₀.bound z b ≤ det₀ z) (holes : ℕ) : Prop :=
  Recorded m₀ cost ξc Ce pts P₀ cert₀.quote.reservation
    (fun ν y _ _ _ => (cost.pick j pl.plan i hi P ν y).1.1) fits holes
    cert₀.bills (fun ν y => (cost.pick j pl.plan i hi P ν y).1.2) g

end OrdinaryReceipt
end Coverage
end
end SectionConjecture.LogBound.TorusSelection
