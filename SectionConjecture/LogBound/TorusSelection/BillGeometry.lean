import SectionConjecture.LogBound.TorusSelection.IssuePair
import SectionConjecture.LogBound.TorusSelection.InvoicePayment
import SectionConjecture.LogBound.TorusLevels.ReindexedInvoice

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

/-- The geometric estimates for this list use precisely the axes and
charts at the recorded ordinals of each of the two orders. -/
abbrev Costs (rates : PacketRates) (heightA heightB room : ℝ) :=
  ListEstimates scale t pair.axes.dep (Fintype.card (RoleSlots.Arc Δ)) pair.scalar.P
    (fun wa => ∀ z x, SeedLines.AxisBound pair.moving z wa
      ⟨(pair.list l).p x, (pair.list l).b x⟩)
    (fun wb => ∀ z x, SeedLines.AxisBound pair.moving z wb
      ⟨(pair.common l).p x, (pair.common l).b x⟩)
    rates heightA heightB room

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
  b₁.ordered_invoice hn ℓ t₁ (rc.order.arc ℓ) (rc.order.common ℓ)
    (ins.rates j) hm₂ cost last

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
    (hn : rawStart pl hi P T₀ j₀ ≤ n) (_d : BeforeLength (scale₁ : ℝ))
    (hm₂ : (2 : ℝ) ^ alt.1.val.val.2.2 ≤ scale₁)
    (terms : P.Label → LabelTerms)
    (static : ∀ l, Nonempty
      (pr.pair.Costs l (terms l) (ins.rates j) (height₁) (commonHeight (q.w j).w P) pl.plan.env.F))
    (last : ∀ l, Nonempty (pk.bs.LastInvoice hn l (terms l))) :
    ∀ l, Nonempty (pk.bs.Invoice hn l (ins.rates j) (pr.pair.fares l (terms l))) := by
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
