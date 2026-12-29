import SectionConjecture.LogBound.TorusSelection.ReplayEstimate
import SectionConjecture.LogBound.TorusSelection.IssueAtPairs

/-!
# Replay at an admitted stage

Use the book and case of this packet for the bounds on the two lists.
Then repeat their original readings on the raw calendar and pay the
terminal at the count that was fixed for this same pair.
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


open IssuedBelts
variable (lifts : ℕ+) (arithmetic : PageTest m₀ ins ξc refs)
variable (pieces : ∀ {j : ℕ} {b : PreparedPlan a.r q.E z.B q.t (q.w j) v.regime}
      {i : ℕ} {hi : b.plan.threshold ≤ i}
      {P : Packet a.r q.E q.D z.B (OrdinaryLevels.refineOpens q.Xp q.Hl (q.U₀ j)).W
        q.t i (q.w j).w.q}
      {Ce : ∀ l : P.Label, MarkedCentres.Centre P l q.Hl}
      {pts : SeedPoints Ls m₀.site.patch m₀.site.right m₀.site.Y a.r P Ce m₀.site.R₀'
        m₀.site.ε m₀.site.δ' F.frames (fun _ => 1) (fun _ => le_rfl)
        (SeedFrames.bottomProduct F.frames 1).val}
      {ν : Request (2 * f.π.a) a.d} {alt : b.plan.Active},
      IssuePair m₀ ins columns ξc (pl := b) (hi := hi) Ce pts (rq := ν) (alt := alt) → ℕ → (P.Label → LabelTerms) → Prop)

set_option maxHeartbeats 400000 in
/-- The estimates at one admitted stage. The stage determines the layout
from the original book. The extra count, tariff and pieces all belong to
the same labelled pair and precede the calendar. Only the estimate on
the issued actions still depends on the raw length. -/
def ReplayPrices (j i : ℕ) : Prop :=
  ∀ w₀ G₁ (b : PreparedPlan a.r q.E z.B q.t (q.w j) v.regime),
    w₀.OnPacket (ins.books j) G₁ b → ins.Prepared j w₀ G₁ b →
    ∀ (hi : b.plan.threshold ≤ i), m₀.site.Ready q j i ∧ ins.InDiscs m₀.seed_discs.choose i →
    MarkedLimits.Accurate a.r q.D b.plan.watch i →
    ∀ (P : Packet a.r q.E q.D z.B (OrdinaryLevels.refineOpens q.Xp q.Hl (q.U₀ j)).W
      q.t i (q.w j).w.q) (Ce : ∀ l : P.Label, MarkedCentres.Centre P l q.Hl)
      (pts : SeedPoints Ls m₀.site.patch m₀.site.right m₀.site.Y a.r P Ce m₀.site.R₀'
        m₀.site.ε m₀.site.δ' F.frames (fun _ => 1) (fun _ => le_rfl)
        (SeedFrames.bottomProduct F.frames 1).val),
    ∀ (ν : Request (2 * f.π.a) a.d) (alt : b.plan.Active)
      (pr : IssuePair m₀ ins columns ξc (pl := b) (hi := hi) Ce pts (rq := ν) (alt := alt)),
    ∀ fixed : pr.Record refs,
    ∀ length jets, pr.Limits length jets →
    ∀ extra t, pr.geometryWith extra t length jets → pieces pr extra t →
    ∀ j₀, ∃ layout : pr.ReplayLayout j₀,
      layout.M = PriceChange.issuedModes (b.plan.modes P hi).orders j₀ extra ∧
      fixed.Estimated lifts arithmetic layout t

set_option maxHeartbeats 400000 in
/-- From the entry and terminal estimates obtain the full replay.
The lift count gives the one size comparison for both window orders.
The invoice is computed before choosing a sufficiently large length. -/
theorem issueReplay_of_prices {j i : ℕ}
    (hlifts : (lifts : ℕ) = Module.finrank (Localization.Away r.P.d) (r.P.Cover Bᵣ.ring))
    (supply : ReplayPrices m₀ ins columns ξc refs lifts arithmetic pieces j i) :
    IssueReplay m₀ ins columns ξc refs lifts (invoiceAt m₀ ins ξc refs) arithmetic
      (fun pr => pr.Inputs refs (pr.jointGeometry (pieces pr))) j i := by
  intro w₀ G₁ b packet prepared hi stage accurate P Ce pts spread T j₀ ν alt pr inputs
  refine IssuePair.invoiced_of_inputs lifts j₀ arithmetic inputs ?_
  intro fixed length jets limits extra t cost selected
  have h := supply w₀ G₁ b packet prepared hi stage accurate P Ce pts ν alt pr
    fixed length jets limits extra t cost selected j₀
  obtain ⟨layout, schedule, estimates⟩ := h
  exact fixed.length_of_estimates hlifts schedule estimates

variable (origin : PageOrigin (F := F) ins columns) (pairs : ∀ {j : ℕ} {b : PreparedPlan a.r q.E z.B q.t (q.w j) v.regime}
      {i : ℕ} {hi : b.plan.threshold ≤ i}
      {P : Packet a.r q.E q.D z.B (OrdinaryLevels.refineOpens q.Xp q.Hl (q.U₀ j)).W
        q.t i (q.w j).w.q}
      (Ce : ∀ l : P.Label, MarkedCentres.Centre P l q.Hl)
      (pts : SeedPoints Ls m₀.site.patch m₀.site.right m₀.site.Y a.r P Ce m₀.site.R₀'
        m₀.site.ε m₀.site.δ' F.frames (fun _ => 1) (fun _ => le_rfl)
        (SeedFrames.bottomProduct F.frames 1).val)
      (ν : Request (2 * f.π.a) a.d) (alt : b.plan.Active),
      Option (IssuePair m₀ ins columns ξc (pl := b) (hi := hi) Ce pts (rq := ν) (alt := alt)))

set_option maxHeartbeats 400000 in
/-- The issue for the selected pages with its arithmetic comparison
retained. The numerical part is exactly the invoice consumed by
`invoice_payment`. The geometric and terminal records refer to the
same labelled pair at every stage. -/
theorem issueAt_of_prices {j i : ℕ}
    (hlifts : (lifts : ℕ) = Module.finrank (Localization.Away r.P.d) (r.P.Cover Bᵣ.ring))
    (admitted : IssueAdmitted m₀ ins columns ξc refs origin
      (fun pr => pr.Inputs refs (pr.jointGeometry (pieces pr))) pairs j i)
    (supply : ReplayPrices m₀ ins columns ξc refs lifts arithmetic pieces j i) :
    IssueAt m₀ ins ξc refs lifts
      (checkedAssignment m₀ ins columns ξc refs origin arithmetic pairs)
      (invoiceAt m₀ ins ξc refs) j i := by
  exact issueAt_of_pairs m₀ ins columns ξc refs lifts
    (invoiceAt m₀ ins ξc refs) origin arithmetic
    (fun pr => pr.Inputs refs (pr.jointGeometry (pieces pr))) pairs admitted
    (issueReplay_of_prices m₀ ins columns ξc refs lifts arithmetic pieces hlifts supply)

end HReading
end Coverage
end
end SectionConjecture.LogBound.TorusSelection
