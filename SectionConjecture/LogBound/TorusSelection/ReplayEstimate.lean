import SectionConjecture.LogBound.TorusSelection.ReplayInvoice

/-!
# The terminal invoice at a replicated pair

Trchoice 61–107 and trcal 194–258. Copy the units and the resets of the
prescribed arc order across the windows. Use the estimate for this
replica on the lead list and zero on the common one.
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
variable {lifts : ℕ+}

set_option quotPrecheck false in
local notation "repWindows" n:max j₀:max =>
  ((((pl.calendar i hi) alt.1).raw j₀).window n : ℕ)

set_option quotPrecheck false in
local notation "repTable" =>
  ((seedSpreadFrames F pl (ins.books j) (ins.pick j pl.plan i hi P)
    (fun _ _ _ => ins.top i) (ins.top i) (fun _ _ _ => le_rfl) ξc).generic.table lifts).prescription

set_option quotPrecheck false in
local notation "repLen" n:max j₀:max =>
  (pl.plan.issuedCounts P hi (pl.calendar i hi) ((repTable).instructions 0)).len n j₀ rq alt

set_option quotPrecheck false in
local notation "repCount" n:max j₀:max =>
  sheetCount Ls F.frames levels₁ order₁ dvd₁ (repWindows n j₀)

local notation "arc₁" lab:max => (rowPair).list lab
local notation "common₁" lab:max => (rowPair).common lab

set_option quotPrecheck false in
local notation "entry₁" => (ins.books j).entry rq (ins.pick j pl.plan i hi P rq alt) .H
local notation "plan₁" => (entry₁).plan
local notation "move₁" => (rowPair).moving
local notation "scalar₁" => (rowPair).scalar
set_option quotPrecheck false in
local notation "pos₁" => lt_trans (show (0 : ℝ) < 1 by exact zero_lt_one) hk₁
set_option quotPrecheck false in
local notation "heat₁" => scaled_pair_fits (plan₁).fit pos₁
set_option quotPrecheck false in
local notation "costs₁" => (fun r => ((entry₁).widths r).map (scale₁ * ·))
set_option quotPrecheck false in
local notation "sites₁" =>
  pairSites scale₁ (cert.bills.input (entry₁).index).moving (cert.bills.input (entry₁).index).scalar
set_option quotPrecheck false in
local notation "mPage" j₀:max => (move₁).page (rowPair).η (j₀ + 3)
local notation "sPage" j₀:max => scalarPage (scalar₁) (j₀ + 3)


open IssuedBelts OperandCosts Scales Arith
variable {pr refs} (data : pr.Record refs)
    (lifts) (j₀ n : ℕ) (c₁ : pr.ReplayLayout j₀)
    (t : P.Label → LabelTerms)

set_option quotPrecheck false in
local notation "dues₁" L:max =>
  WindowEntries (move₁) (rowPair).η (scalar₁) (j₀ + 3) c₁.M (repWindows n j₀) c₁.d
    heat₁ (.leaf (entry₁).pick) (plan₁).q (plan₁).hc (plan₁).K (plan₁).hz
    c₁.layout c₁.dyadic n (L).p (L).b (L).φ (depth := (L).depth) (L).S (L).ξ (L).ax
    (N := repLen n j₀) (P.two (q.w j).w) j₀ pl.plan.cutoff
    (Placements.fixedMargin (a.r.round.k i) (z.δ / 100) j₀) pl.plan.env

set_option quotPrecheck false in
local notation "starts" => rawStart pl hi P (repTable) j₀
local notation "baseH" => ordinary a.r.window.toBand (a.r.round.k i)
local notation "majorH" => baseH + ramp a.r.window.toBand (a.r.round.k i)

variable {j₀ n} (hn : rawStart pl hi P (((seedSpreadFrames F pl (ins.books j) (ins.pick j pl.plan i hi P)
          (fun _ _ _ => ins.top i) (ins.top i) (fun _ _ _ => le_rfl) ξc).generic.table lifts).prescription) j₀ ≤ n)

set_option genInjectivity false in
set_option genSizeOfSpec false in
set_option maxHeartbeats 400000 in
/-- Price the two preparations at the actual axes and pay one unit of
signal for the terminal estimate on the arc. No position in either
list is chosen in response to the price. -/
structure ReplayLayout.Estimable where
  arcDue : ∀ l, dues₁ (arc₁ l)
  commonDue : ∀ l, dues₁ (common₁ l)
  bill : ∀ l, TerminalEstimate (t l) (a.r.round.k i) baseH majorH
    (scalar₁).P (arc₁ l).L (arc₁ l).depth ((arc₁ l).order RoleSlots.time)
    (OperandPairs.orders hn alt).taylor
  units₀ : ∀ l, Fin (ordA l).marks → Air (arc₁ l).Y (arc₁ l).L (c₁.M n × (sPage j₀) n)
  carries : ∀ l x, (bill l).price.Carries (units₀ l x)
  pit : ∀ l, VolumeComparison.tick n * (5 * (bill l).price.pit (arc₁ l).S) ≤
    signal scale₁ j₀ * 1
  roomA : ∀ l, (arcDue l).moves + (arcDue l).scalar + 1 ≤ pl.plan.env.F
  roomB : ∀ l, (commonDue l).moves + (commonDue l).scalar ≤ pl.plan.env.F

variable {lifts c₁ t hn}
    (due : ReplayLayout.Estimable lifts c₁ t hn)
    (size : (pl.plan.issuedCounts P hi (pl.calendar i hi)
      ((((seedSpreadFrames F pl (ins.books j) (ins.pick j pl.plan i hi P)
          (fun _ _ _ => ins.top i) (ins.top i) (fun _ _ _ => le_rfl) ξc).generic.table lifts).prescription).instructions 0)).len n j₀ rq alt =
      sheetCount Ls F.frames (fun _ : ϑ => ins.top i)
        ((Ls.family F.frames).orderUpTo (ins.top i))
        (Ls.dvd_orderUpTo F.frames (fun _ => ins.top i) (top := ins.top i) (fun _ => le_rfl))
        ((((pl.calendar i hi) alt.1).raw j₀).window n : ℕ))

set_option maxHeartbeats 400000 in
/-- Pay exactly the terminal gates at the issued arc ordinals. -/
def ReplayLayout.Estimable.payments : c₁.Charges lifts n where
  lead l := (due.arcDue l).lead (arc_windows (pts := pts) n j₀ size l)
    (arc₁ l).reset (due.units₀ l) (due.bill l).price (due.carries l) (due.pit l) (due.roomA l)
  inside l := (due.commonDue l).inside (due.roomB l)

set_option maxHeartbeats 400000 in
/-- The equality of the two actions at any window follows from the
definition of the lead payment, including the original permutation. -/
def Record.at_length : data.Replay lifts n j₀ where
  layout := c₁
  paid := due.payments size
  size := size
  terminal _ := rfl

set_option maxHeartbeats 400000 in
/-- Both final prices are read directly from these charges. -/
theorem Record.last_at_length (l : P.Label) :
    Nonempty ((data.at_length due size).package.bs.LastInvoice hn l (t l)) :=
  ⟨⟨due.bill l, rfl, rfl⟩⟩

variable (lifts) (arithmetic : PageTest m₀ ins ξc refs)

set_option maxHeartbeats 400000 in
/-- Retain the digit and terminal data on the actual paid package.
The equality of the two lengths determines the transport uniquely. -/
def Record.Estimated (layout : pr.ReplayLayout j₀)
    (t : P.Label → LabelTerms) : Prop :=
  ∀ᶠ n in atTop, ∀ hx : starts ≤ n,
    ∃ price : ReplayLayout.Estimable lifts layout t hx,
      ∀ sz : repLen n j₀ = repCount n j₀,
        let pk := (data.at_length price sz).package
        arithmetic Ce pts pk.bs pk.rc pk.ac

variable {lifts arithmetic}

set_option maxHeartbeats 400000 in
/-- A common tail of the two entry charges and the terminal estimates
gives the packages for this replica. The comparison of lengths uses
the same ordered fibres in every window. -/
theorem Record.length_of_estimates {extra : ℕ}
    (hlifts : (lifts : ℕ) = Module.finrank (Localization.Away r.P.d) cover)
    (schedule : c₁.M = PriceChange.issuedModes (pl.plan.modes P hi).orders j₀ extra)
    (charges : data.Estimated lifts arithmetic c₁ t) :
    data.AtLength lifts j₀ arithmetic extra t := by
  filter_upwards [charges] with n charged
  intro hx
  obtain ⟨price, issued⟩ := charged hx
  have sz := replay_size (pts := pts) (ξc := ξc) (ins := ins) (hi := hi)
    (rq := rq) (alt := alt) n j₀ hlifts
  exact ⟨data.at_length price sz, schedule, data.last_at_length price sz, issued sz⟩

end IssuePair
end HReading
end Coverage
end
end SectionConjecture.LogBound.TorusSelection
