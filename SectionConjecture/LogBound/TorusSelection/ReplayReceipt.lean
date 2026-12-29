import SectionConjecture.LogBound.TorusSelection.ReplayPanel

/-!
# Receipt of the replayed lists

Preserve the issue, including every original mark, in the input
to the two day banks of trchoice 371–425.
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

variable {pr} {n j₀ : ℕ} (c₁ : pr.ReplayLayout j₀)
variable (lifts n)

variable {c₁ lifts n}
    (pay : c₁.Charges lifts n)
    (size : (pl.plan.issuedCounts P hi (pl.calendar i hi)
      ((((seedSpreadFrames F pl (ins.books j) (ins.pick j pl.plan i hi P)
          (fun _ _ _ => ins.top i) (ins.top i) (fun _ _ _ => le_rfl) ξc).generic.table lifts).prescription).instructions 0)).len n j₀ rq alt =
      sheetCount Ls F.frames (fun _ : ϑ => ins.top i)
        ((Ls.family F.frames).orderUpTo (ins.top i))
        (Ls.dvd_orderUpTo F.frames (fun _ => ins.top i) (top := ins.top i) (fun _ => le_rfl))
        ((((pl.calendar i hi) alt.1).raw j₀).window n : ℕ))
    (roles : pr.Positions)

set_option quotPrecheck false in
local notation "rows₁" => ReplayLayout.Charges.belts (pay := pay) (size := size) (roles := roles)

set_option maxHeartbeats 400000 in
/-- Both inverse orders are identity maps on the original ordinals.
The window order built into the two rows already performs the cast. -/
def ReplayLayout.Charges.ordered : InOrder m₀ ins ξc Ce pts (rows₁) where
  size := size
  arc _ := Equiv.refl _
  common _ := Equiv.refl _
  first _ _ := rfl
  second _ _ := rfl

set_option maxHeartbeats 400000 in
/-- Keep the representative ticket at the same ordinal. -/
def ReplayLayout.Charges.registration :
    (rows₁).Registered F.frames levels₁ where
  arc lab := (arc₁ lab).ticket
  common lab := (common₁ lab).ticket

set_option quotPrecheck false in
local notation "reg₁" => ReplayLayout.Charges.registration (pay := pay) (size := size) (roles := roles)

variable (refs) (late : refs.start j ≤ i) (ready : m₀.site.Ready q j i)

set_option maxHeartbeats 400000 in
/-- Replay the recorded source equations at the registered reference.
Neither of the two lifts is reselected at the new length. -/
def ReplayLayout.Charges.receipt
    (sources : pr.SourceRows (refs.reference j i late ready).fixedInstruction.rule)
    (arc : ∀ l h, ((rowPair).list l |>.ticket h).Original)
    (common : ∀ l h, ((rowPair).common l |>.ticket h).Original)
    (arcLine : ∀ l h (t : (rowPair).B × Fin (move₁).N),
      ((rowPair).list l |>.ticket h).line t.1 = ((rowPair).sources t).i)
    (commonLine : ∀ l h (t : (rowPair).B × Fin (move₁).N),
      ((rowPair).common l |>.ticket h).line t.1 = ((rowPair).sources t).i)
    (start : ∀ t, ((rowPair).sources t).g (((rowPair).sources t).pr 0) = 1) :
    Receipt m₀ ins ξc Ce pts (rows₁) refs where
  late := ⟨late⟩
  ready := ⟨ready⟩
  height := ⟨rfl⟩
  window := ⟨rfl⟩
  order := ReplayLayout.Charges.ordered (pay := pay) (size := size) (roles := roles)
  registered := reg₁
  originalArc := ⟨arc⟩
  originalCommon := ⟨common⟩
  sources := (rowPair).sources
  lineArc := ⟨arcLine⟩
  lineCommon := ⟨commonLine⟩
  start := ⟨start⟩
  rows := ⟨sources⟩

set_option maxHeartbeats 400000 in
/-- Check the terminal action against the original permutation. -/
def ReplayLayout.Charges.actions
    (reset : ∀ l, ((rows₁).lead l).T =
      ((rows₁).lead l).resetActions (pay.lead l).units₀ (arc₁ l).reset) :
    ArcActions m₀ ins (rows₁) where
  units l := (pay.lead l).units₀
  reset l := (arc₁ l).reset
  last := ⟨reset⟩
  mesh := ⟨fun l => (roles l).arcMesh⟩
  depth := ⟨fun l => (roles l).arcPitch⟩

end IssuePair
end HReading
end Coverage
end
end SectionConjecture.LogBound.TorusSelection
