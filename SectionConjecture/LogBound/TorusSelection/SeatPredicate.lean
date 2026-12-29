import SectionConjecture.LogBound.TorusSelection.IssueOrders
import SectionConjecture.LogBound.TorusSelection.MenuFunding

/-!
# Ordinary receipts at the unique reservation chosen for the input

Trchoice 348–425. The rule can be evaluated even before a proof that
the price input is admitted. At an admitted price the input has the
specific moving and scalar formats of the menu. Recover the receipt
at the original centres using that very price input.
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

set_option maxHeartbeats 400000 in
/-- The ordinary rule on a seat. The type changes only account for
the formats appearing abstractly in the rule's arguments. Both the
certificate and the price input are identified, before choosing any
mark. -/
def atSeat {st : SourceTerms} {tf : ScalarFormats} {c : PriceCert v st tf}
    (d : PriceInputs q c) (j : ℕ) (b : PreparedPlan a.r q.E z.B q.t (q.w j) v.regime)
    (i : ℕ) (hi : b.plan.threshold ≤ i)
    (P : Packet a.r q.E q.D z.B (OrdinaryLevels.refineOpens q.Xp q.Hl (q.U₀ j)).W
      q.t i (q.w j).w.q)
    (seat : OrdinarySeat m₀.site st P)
    (dc : b.DirectCommon (SpreadSheets.Base (r.P.fromSpread Bᵣ.ring)) lifts i hi P a.d)
    (o : dc.Ordinary) (g : dc.Origin o) : Prop :=
  seat.pages = menu.frames ∧
  ∃ (c' : PriceCert v (SourceTerms.of_frames z menu.frames 6) menu.scalar)
    (d' : PriceInputs q c'), HEq c c' ∧ HEq d d' ∧
      ∃ h : menu.Funded floor probe d',
        AtMenu m₀ ξc seat.Ce seat.pts g menu.frames d' h.large h.holeBound

variable {menu floor probe ξc lifts m₀}
    {cert : PriceCert v (SourceTerms.of_frames z menu.frames 6) menu.scalar}
    {ins : PriceInputs q cert}

set_option maxHeartbeats 400000 in
/-- At the menu, the rule gives the receipt for the fixed reservation.
The proofs of funding can differ by proof irrelevance. -/
theorem atSeat_iff (funded : menu.Funded floor probe ins)
    {j i : ℕ} {b : PreparedPlan a.r q.E z.B q.t (q.w j) v.regime}
    {hi : b.plan.threshold ≤ i}
    {P : Packet a.r q.E q.D z.B (OrdinaryLevels.refineOpens q.Xp q.Hl (q.U₀ j)).W
      q.t i (q.w j).w.q}
    (seat : OrdinarySeat m₀.site (SourceTerms.of_frames z menu.frames 6) P)
    (pages : seat.pages = menu.frames)
    {dc : b.DirectCommon (SpreadSheets.Base (r.P.fromSpread Bᵣ.ring)) lifts i hi P a.d}
    {o : dc.Ordinary} (g : dc.Origin o) :
    atSeat menu floor probe ξc lifts m₀ ins j b i hi P seat dc o g ↔
      AtMenu m₀ ξc seat.Ce seat.pts g menu.frames ins funded.large funded.holeBound := by
  constructor
  · intro stored
    obtain ⟨_, c', d', hc, hd, _, record⟩ := stored
    have ec := eq_of_heq hc
    subst c'
    have ed := eq_of_heq hd
    subst d'
    exact record
  · exact fun record => ⟨pages, cert, ins, HEq.rfl, HEq.rfl, funded, record⟩

set_option maxHeartbeats 400000 in
/-- Recover all the ordinary readings in the form required by the
bank construction and by the calls on the selected packet. -/
theorem records_of_rule (R : SeedRules r C Ls F Menus) (hin : R.inputs m₀ ins)
    (funded : menu.Funded floor probe ins)
    (pages : R.pages m₀ = menu.frames)
    (rule : R.ordOk m₀ ins = atSeat menu floor probe R.ξc R.lifts m₀ ins) :
    RecordsAt menu.frames m₀ ins funded.large funded.holeBound R hin := by
  intro j b i hi P Ce pts dc o g
  unfold SeedRules.seatedOk
  rw [rule]
  exact (atSeat_iff funded _ pages g).mp

end OrdinaryReceipt
end Coverage
end
end SectionConjecture.LogBound.TorusSelection
