import SectionConjecture.LogBound.TorusSelection.ReplayPackage
import SectionConjecture.LogBound.TorusSelection.ReplayGeometry
import SectionConjecture.LogBound.PriceChange.TerminalIssue

/-!
# The original fares of the replayed belts

Trchoice 34–107 and 371–425. The two lists and the frame of the
ramp are fixed before the choice of the length. The same terminal
estimate supplies the last charge on the replay and on its invoice.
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

attribute [local instance] ListTerms.finite ListTerms.tails PacketRates.finite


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

namespace HReading

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open FormalFlags MarkedSystems
open SeedEstimates.CircleSeed.GeometricTree
open SeedEstimates.CircleSeed.GeometricTree.Ordinary
open SeedEstimates.CircleSeed.GeometricTree.Ordinary.DisplayColumns
open Schanuel Presentation
open OAI.Analysis.Harmonic
open scoped Alphabet Grid
attribute [local instance] beltGateSky Clarity.holds

variable [Tangent.Current] {Kd : IntermediateField ℚ ℂ} {Pd : Desk Kd → Prop}
    {d₀ E : Subtype Pd} {Ng : Generators d₀} {Bt : Tests Ng}
    {live : LivePlan (admissible d₀ Bt.selection) E} {height degree rank : ℕ}
    {flag : ModuleFlag Kd (PeriodFlags.Ix height degree rank)}
    {panel : Panel 2 E.1 (PeriodFlags.Ix height degree rank)}
    {central : CentralPlan (admissible d₀ Bt.selection) E panel flag live}
    (columns : DisplayColumns central) (ξc : r.P.Cover Bᵣ.ring →+* ℂ)
    (refs : References m₀ ins)

variable {j : ℕ} {pl : PreparedPlan a.r q.E z.B q.t (q.w j) v.regime}
    {i : ℕ} {hi : pl.plan.threshold ≤ i}
    {P : Packet a.r q.E q.D z.B (OrdinaryLevels.refineOpens q.Xp q.Hl (q.U₀ j)).W
      q.t i (q.w j).w.q}
    (Ce : ∀ l : P.Label, MarkedCentres.Centre P l q.Hl)
    (pts : SeedPoints Ls m₀.site.patch m₀.site.right m₀.site.Y a.r P Ce m₀.site.R₀'
      m₀.site.ε m₀.site.δ' F.frames (fun _ => 1) (fun _ => le_rfl)
      (SeedFrames.bottomProduct F.frames 1).val)
    {rq : Request (2 * f.π.a) a.d} {alt : pl.plan.Active}

local notation "cover" => r.P.Cover Bᵣ.ring
local notation "Δ₁" => Division.Slots e.Y e.Y f.π.a
local notation "levels₁" => (fun _ : ϑ => ins.top i)
set_option quotPrecheck false in
local notation "order₁" => (Ls.family F.frames).orderUpTo (ins.top i)
local notation "dvd₁" =>
  Ls.dvd_orderUpTo F.frames levels₁ (top := ins.top i) (fun _ => le_rfl)
local notation "tower" => AtOrder.joint Ls F.frames levels₁ order₁ dvd₁
set_option quotPrecheck false in
local notation "five₁" =>
  (fun u y => (ins.books j).templates (u, ins.pick j pl.plan i hi P u y))
set_option quotPrecheck false in
local notation "hk₁" => one_lt_two.trans_le (P.two (q.w j).w)
set_option quotPrecheck false in
local notation "ordA" l:max => marksLeft (pl := pl) (hi := hi) (rq := rq) (alt := alt) m₀ ins ξc Ce pts l
set_option quotPrecheck false in
local notation "ordB" l:max => marksRight (pl := pl) (hi := hi) (rq := rq) (alt := alt) m₀ ins ξc Ce pts l
local notation "ys₀" => m₀.site.S.b
set_option quotPrecheck false in
local notation "inc₁" =>
  (fun j : (ys₀).J => Sum.inr (Sum.inl ((ys₀).index j) : Δ₁))
set_option quotPrecheck false in
local notation "free₁" =>
  (fun j : (ys₀).J => wire_free (Sum.inl ((ys₀).index j) : Δ₁))
local notation "argsR" => m₀.site.right.r ∘ m₀.site.right.coord
local notation "incl" => fromCover m₀.site.patch.plus.toRingHom cover


open OperandCosts OperandSheets JointPlan Schanuel.ThermalPrice CostedLists
open PlacementMean RowLaws SignedSamples BoundaryCosts.Physical
open CAT Window HodgeBounds.DiagramBounds ShiftedLattice
open InternalSheets Circuit HodgeBounds.DiagramBounds
open Seating Arena SeedCompilation Adapter Construction Schanuel.ThermalPrice

attribute [local instance] PhysicalIssue.finiteB PhysicalIssue.finiteI
  ArcList.vars ArcList.field ArcList.number CommonList.vars CommonList.field CommonList.number

namespace IssuePair

variable {m₀ ins columns ξc Ce pts}
    (pr : IssuePair m₀ ins columns ξc (pl := pl) (hi := hi) Ce pts (rq := rq) (alt := alt))

set_option quotPrecheck false in
local notation "rowPair" => pr.pair
local notation "scale₁" => (a.r.round.k i : ℝ)
variable {lifts : ℕ+} {j₀ : ℕ}

set_option quotPrecheck false in
local notation "repWindows" n:max j₀:max =>
  ((((pl.calendar i hi) alt.1).raw j₀).window n : ℕ)

set_option quotPrecheck false in
local notation "repTable" =>
  ((seedSpreadFrames F pl (ins.books j) (ins.pick j pl.plan i hi P)
    (fun _ _ _ => ins.top i) (ins.top i) (fun _ _ _ => le_rfl) ξc).generic.table lifts).prescription

open IssuedBelts OperandCosts Scales Arith

set_option quotPrecheck false in
local notation "starts" => rawStart pl hi P (repTable) j₀
variable {pr refs} (data : pr.Record refs) (lifts j₀)
    (arithmetic : PageTest m₀ ins ξc refs)

set_option maxHeartbeats 400000 in
/-- At the chosen length the two last prices are the displayed ramp
plus the regular steps on the lead list, and zero on the common list.
The number of steps is shared by every label. -/
def Record.AtLength (extra : ℕ) (t : P.Label → LabelTerms) : Prop :=
  ∀ᶠ n in atTop, ∀ hn : starts ≤ n,
    ∃ day : data.Replay lifts n j₀,
      day.layout.M = PriceChange.issuedModes (pl.plan.modes P hi).orders j₀ extra ∧
      (∀ l, Nonempty (day.package.bs.LastInvoice hn l (t l))) ∧
      arithmetic Ce pts day.package.bs day.package.rc day.package.ac

set_option maxHeartbeats 400000 in
/-- Charge only the original two lists. The arbitrary new length and
the changing Taylor order enter the terminal certificate, never the
choice of the two fares. -/
theorem Record.invoiced {length jets : ℕ} (limits : pr.Limits length jets)
    {extra : ℕ} {t : P.Label → LabelTerms}
    (costs : pr.geometryWith extra t length jets)
    (schedules : data.AtLength lifts j₀ arithmetic extra t) :
    ∃ (d : BeforeLength scale₁) (bounds : P.Label → OriginalFares scale₁),
      ∀ᶠ n in atTop, ∀ hn : starts ≤ n,
        ∃ pk : IssuePackage m₀ ins columns ξc refs Ce pts pr (repTable) (z.δ / 100) n j₀,
          Controlled m₀ ins ξc refs Ce pts pk.bs pk.rc d ∧
            invoiceAt m₀ ins ξc refs Ce pts pk.bs pk.rc pk.ac hn d bounds ∧
            arithmetic Ce pts pk.bs pk.rc pk.ac := by
  obtain ⟨hm₂, _, static⟩ := costs
  refine Record.replay (data := data) (lifts := lifts) (j₀ := j₀) limits
    (invoiceAt m₀ ins ξc refs) arithmetic (fun l => pr.pair.fares l (t l))
    (fun {_} hn pk => (∀ l, Nonempty (pk.bs.LastInvoice hn l (t l))) ∧
      arithmetic Ce pts pk.bs pk.rc pk.ac) ?_ ?_
  · filter_upwards [schedules] with n step
    intro hn
    obtain ⟨day, _, last⟩ := step hn
    exact ⟨day, last⟩
  · intro n hn pk last
    exact ⟨pk.invoice_of_last hn (pr.beforeLength length jets) hm₂ t static last.1, last.2⟩


set_option maxHeartbeats 400000 in
/-- At one replica keep the original lists and the same witnesses
for the two entry bounds, the invoice and the physical terminal. -/
theorem invoiced_of_inputs {pieces : ℕ → (P.Label → LabelTerms) → Prop}
    (inputs : pr.Inputs refs (pr.jointGeometry pieces))
    (produce : ∀ (fixed : pr.Record refs) {length jets}, pr.Limits length jets →
      ∀ {extra t}, pr.geometryWith extra t length jets → pieces extra t →
        fixed.AtLength lifts j₀ arithmetic extra t) :
    ∃ (d : BeforeLength scale₁) (bounds : P.Label → OriginalFares scale₁),
      ∀ᶠ n in atTop, ∀ hn : starts ≤ n,
        ∃ pk : IssuePackage m₀ ins columns ξc refs Ce pts pr (repTable) (z.δ / 100) n j₀,
          Controlled m₀ ins ξc refs Ce pts pk.bs pk.rc d ∧
            invoiceAt m₀ ins ξc refs Ce pts pk.bs pk.rc pk.ac hn d bounds ∧
            arithmetic Ce pts pk.bs pk.rc pk.ac := by
  obtain ⟨fixed, length, jets, limits, extra, t, costs, steps⟩ := pr.fixed_record refs inputs
  exact fixed.invoiced lifts j₀ arithmetic limits costs (produce fixed limits costs steps)

end IssuePair
end HReading
end Coverage
end
end SectionConjecture.LogBound.TorusSelection
