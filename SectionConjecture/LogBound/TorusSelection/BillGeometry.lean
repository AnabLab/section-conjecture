import SectionConjecture.LogBound.TorusSelection.IssuePair
import SectionConjecture.LogBound.TorusSelection.InvoicePayment
import SectionConjecture.LogBound.TorusLevels.LastInvoice

/-!
# H charges of a fixed pair of lists and its replay

Trchoice 34–107 and 371–425. The invoice uses one table per label.
All geometric estimates are made at the original ordinals. Replaying
the pair can permute these ordinals. The only further data for the
prices come from the day's terminal calculation.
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
    {T₀ : Prescriptions (2 * f.π.a) a.d pl.plan.Active} {η : ℝ} {n j₀ : ℕ}
    {rq : Request (2 * f.π.a) a.d} {alt : pl.plan.Active}
    (b₁ : IssuedBelts pl hi P T₀ η (Division.Slots e.Y e.Y f.π.a) ins.r₀
      (TorusLevels.ruleCharge m₀.site.Q).value n j₀ rq alt)


open IssuedBelts OperandCosts Scales Arith Real

variable {m₀ ins columns ξc refs Ce pts b₁}

namespace PhysicalPair
 
attribute [local instance] PhysicalIssue.finiteB PhysicalIssue.finiteI

variable {labels : Type} {marks marksB : labels → ℕ}
    {Δ : Type} [Fintype Δ] {o₁ d r₀ : ℕ} {exponent charge : ℝ}
    {scale level : ℕ} {frames : ∀ t, MarkedCharts.SeedFrames (Ls.line t).cage.W}
    (pair : PhysicalPair labels marks marksB Δ o₁ d r₀ exponent charge scale level Ls frames)
    (l : labels) (t : LabelTerms)

/-- Use the two finite original lists, including all their marked
rows, with the fixed scalar program and the chosen terminal frame. -/
def fares : OriginalFares scale where
  B := pair.B
  finiteB := pair.finiteB
  ι := pair.ι
  finiteI := pair.finiteI
  J := pair.J
  α := pair.α
  η := pair.η'
  moving := pair.moving
  scalar := pair.scalar
  marks := fun flag => if flag then Fin (marksB l) else Fin (marks l)
  finiteMarks := by intro flag; cases flag <;> exact inferInstanceAs (Fintype (Fin _))
  rows := fun flag => by
    cases flag
    · exact (pair.list l).p
    · exact (pair.common l).p
  N := t.N
  pos := t.pos
  frame := t.frame
  fin := t.fin

set_option genInjectivity false in
set_option genSizeOfSpec false in
/-- Geometric hypotheses on the original pair at this label. The actual
rates and height parameters belong to the packet. Only the visible
entries on each of the two lists need the substitution bounds. -/
structure Costs (rates : PacketRates) (heightA heightB room : ℝ) where
  same : rates = t.tariff.table.rates
  hk : 1 ≤ (scale : ℝ)
  dep : pair.axes.dep = RoleSlots.Depths.atPitch t.tariff.cusp t.tariff.delta t.tariff.time
    scale pair.axes.dep.a t.tariff.hc t.tariff.hd t.tariff.ht (zero_lt_one.trans_le hk)
  card : (Fintype.card (RoleSlots.Arc Δ) : ℝ) ≤ room
  depth : ℕ
  charged : pair.scalar.P.Charged depth (1 + log scale) t.tariff.pool
  arcHeight : 1 + log scale ≤ heightA
  commonHeightBound : 1 + log scale ≤ heightB
  geom : 0 ≤ t.tariff.geom
  inverse : 0 ≤ t.tariff.inverse
  invCost : Emb.Budget t.inv.val t.tariff.inverse
  amount : t.tariff.lifts → ℝ
  positive : ∀ z, 0 ≤ amount z
  total : ∀ z, amount z + t.tariff.pool +
    (Radial.archRate t.tariff.prime t.tariff.coeff t.tariff.L + 4) + t.tariff.geom + 4 ≤
      t.tariff.amount z
  /-- Reserve the full origin term once for the time direction of
  the regular terminal budget. The common bound stays at every lift. -/
  origin : ∃ z : t.tariff.lifts, t.tariff.inverse + (t.tariff.pool : ℝ) +
    (Radial.archRate t.tariff.prime t.tariff.coeff t.tariff.L + 4) + t.tariff.geom + 4 ≤
      t.tariff.amount z
  moved : t.tariff.lifts → HodgeBounds.CompositeHeights.Airy qbar
  movedCost : ∀ z, Emb.Budget (moved z).val (amount z * (1 + log scale) * heightB)
  arcAxes : ∀ wa, t.tariff.ArcBound scale pair.scalar.P t.inv wa →
    ∀ z x, SeedLines.AxisBound pair.moving z wa ⟨(pair.list l).p x, (pair.list l).b x⟩
  commonAxes : ∀ wb, t.tariff.InsideBound scale pair.scalar.P moved wb →
    ∀ z x, SeedLines.AxisBound pair.moving z wb ⟨(pair.common l).p x, (pair.common l).b x⟩

end PhysicalPair

local notation "scale₁" => a.r.round.k i
local notation "height₁" => PriceBounds.ordinary a.r.window.toBand scale₁ + PriceBounds.ramp a.r.window.toBand scale₁

variable (pr : IssuePair m₀ ins columns ξc Ce pts (pl := pl) (hi := hi) (rq := rq) (alt := alt))

set_option maxHeartbeats 400000 in
/-- Before replication, choose the frame and tariff on each label.
A single extra count gives the calendar of the whole belt.
The bounds on the number of visits and jets are charged in Limits. -/
def IssuePair.geometryWith (extra : ℕ) (t : P.Label → LabelTerms) (_length _jets : ℕ) : Prop :=
  (2 : ℝ) ^ alt.1.val.val.2.2 ≤ scale₁ ∧
  (∀ l, Fintype.card ((t l).tariff.shape (t l).plan).Q = extra) ∧
  ∀ l, Nonempty
    (pr.pair.Costs l (t l) (ins.rates j) (height₁) (commonHeight (q.w j).w P) pl.plan.env.F)


omit [Tangent.Current] in
/-- Both local ranges are unchanged by the inverse ordering of a receipt.
This includes an empty day because the two orders are equivalent. -/
private theorem listed_ranges {B₀ : Type} [Fintype B₀] {ι₀ : B₀ → Type} [∀ z, Finite (ι₀ z)]
    {k₀ J₀ α₀ η₀ : ℝ} {v₀ : Moving ι₀ k₀ J₀ α₀} {I₀ D₀ : Type}
    (x : I₀ → HRead v₀) (s : SeedEstimates.Program k₀ η₀ J₀ α₀) (e₀ : I₀ ≃ D₀) :
    Set.range (BeltRows.pointFares x) =
      Set.range (BeltRows.pointFares (fun h => x (e₀.symm h))) ∧
    Set.range (BeltRows.seedFares s I₀) = Set.range (BeltRows.seedFares s D₀) := by
  refine ⟨BeltRows.original_range _ _ e₀ e₀.surjective ?_,
    BeltRows.original_range _ _ e₀ e₀.surjective (fun _ => rfl)⟩
  exact fun h => congrArg (BeltRows.pointFares x) (e₀.symm_apply_apply h).symm

omit [Tangent.Current] in
/-- Pull back the estimate using the exact order, including repeated entries. -/
private theorem all_rows {I D : Type} (e : I ≃ D) (Q : I → Prop)
    (h : ∀ j, Q (e.symm j)) (i : I) : Q i :=
  Eq.mp (congrArg Q (e.symm_apply_apply i)) (h (e i))

variable (rc : Receipt m₀ ins ξc Ce pts b₁ refs) (ac : ArcActions m₀ ins b₁)
    (hn : rawStart pl hi P T₀ j₀ ≤ n) (ℓ : P.Label) (t₁ : LabelTerms)

local notation "pair₀" => pairPhysical m₀ ins ξc refs Ce pts b₁ rc ac

set_option maxHeartbeats 400000 in
/-- Combine the fixed estimates with this day's two terminal budgets.
Both the marks and their annotations use the inverse receipt order. -/
theorem invoice_of_bills (hm₂ : (2 : ℝ) ^ alt.1.val.val.2.2 ≤ scale₁)
    (cost : (pair₀).Costs ℓ t₁ (ins.rates j) (height₁) (commonHeight (q.w j).w P) pl.plan.env.F)
    (last : b₁.LastInvoice hn ℓ t₁) :
    Nonempty (b₁.Invoice hn ℓ (ins.rates j) ((pair₀).fares ℓ t₁)) :=
  ⟨{ tariff := t₁.tariff
     plan := t₁.plan
     same := cost.same
     hk := cost.hk
     dep := cost.dep
     card := cost.card
     lead := listed_ranges (b₁.lead ℓ).p b₁.s₀ (rc.order.arc ℓ)
     inside := listed_ranges (b₁.inside ℓ).p b₁.s₀ (rc.order.common ℓ)
     depth := cost.depth
     charged := cost.charged
     arcHeight := cost.arcHeight
     commonHeightBound := cost.commonHeightBound
     geom := cost.geom
     inverse := cost.inverse
     inv := t₁.inv
     invCost := cost.invCost
     amount := cost.amount
     positive := cost.positive
     total := cost.total
     moved := cost.moved
     movedCost := cost.movedCost
     arcAxes := fun wa ha z => all_rows (rc.order.arc ℓ)
       (fun x => SeedLines.AxisBound b₁.v z wa ⟨(b₁.lead ℓ).p x, (b₁.lead ℓ).b x⟩)
       (cost.arcAxes wa ha z)
     commonAxes := fun wb hb z => all_rows (rc.order.common ℓ)
       (fun x => SeedLines.AxisBound b₁.v z wb ⟨(b₁.inside ℓ).p x, (b₁.inside ℓ).b x⟩)
       (cost.commonAxes wb hb z)
     hm₂ := hm₂
     x := last.bill.x
     y := last.bill.y
     l₀ := last.bill.l₀
     u := last.bill.u
     regular := last.bill.regular
     hx := last.bill.hx
     hy := last.bill.hy
     hu := last.bill.hu
     meshX := last.bill.meshX
     meshY := last.bill.meshY
     offset := last.bill.offset
     lastA := last.lastA
     lastB := last.lastB
     clock := last.bill.clock
     shared := last.bill.shared
     pure := last.bill.pure }⟩

variable {pr hn}

omit [Tangent.Current] in
/-- The package equality transports the premise and conclusion together. -/
private theorem charge_at_pair {I : Type*} {x y : I} (e : x = y) (C : I → Type*)
    (Q : I → Prop) (h : C x → Q x) (p : Nonempty (C y)) : Q y := by
  subst y
  exact p.elim h

set_option maxHeartbeats 400000 in
/-- Read the terminal invoice on the very issue giving the two lists.
The prices in the conclusion only refer to the original pair. -/
theorem IssuePackage.invoice_of_last
    (pk : IssuePackage m₀ ins columns ξc refs (pl := pl) (hi := hi)
      (rq := rq) (alt := alt) Ce pts pr T₀ η n j₀)
    (hn : rawStart pl hi P T₀ j₀ ≤ n) (d : BeforeLength (scale₁ : ℝ))
    (hm₂ : (2 : ℝ) ^ alt.1.val.val.2.2 ≤ scale₁)
    (terms : P.Label → LabelTerms)
    (static : ∀ l, Nonempty
      (pr.pair.Costs l (terms l) (ins.rates j) (height₁) (commonHeight (q.w j).w P) pl.plan.env.F))
    (last : ∀ l, Nonempty (pk.bs.LastInvoice hn l (terms l))) :
    @(invoiceAt m₀ ins ξc refs) j pl i hi P Ce pts T₀ η n j₀ rq alt pk.bs pk.rc pk.ac hn d
      (fun l => pr.pair.fares l (terms l)) := by
  intro l
  exact charge_at_pair pk.same
    (fun u => u.Costs l (terms l) (ins.rates j) (height₁) (commonHeight (q.w j).w P)
      pl.plan.env.F)
    (fun u => Nonempty (pk.bs.Invoice hn l (ins.rates j) (u.fares l (terms l))))
    (fun cost => (last l).elim fun bill =>
      invoice_of_bills (m₀ := m₀) (ins := ins) (ξc := ξc) (refs := refs)
        (pl := pl) (hi := hi) (Ce := Ce) (pts := pts) (b₁ := pk.bs) pk.rc pk.ac hn l
        (terms l) hm₂ cost bill)
    (static l)

end HReading
end Coverage
end
end SectionConjecture.LogBound.TorusSelection
