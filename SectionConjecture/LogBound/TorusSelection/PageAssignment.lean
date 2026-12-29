import SectionConjecture.LogBound.SeedEstimates.AssignedPage
import SectionConjecture.LogBound.TraceCharts.TableAt
import SectionConjecture.LogBound.TorusSelection.PhysicalIssue

/-!
# The display examined by the measured H reading

A packet fixes the page and physical order for each alternative. It has
no entry at a stage at which the program is not issued. The tests for
one particular day read the same assignment in the original order.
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

set_option maxHeartbeats 400000 in
/-- A partial assignment before the window length, the replica, the
strike and the eventual matching. Both components are fixed together.
The stage construction uses the columns of the displayed H plan. -/
abbrev Assignments :=
  ∀ {j : ℕ} {b : PreparedPlan a.r q.E z.B q.t (q.w j) v.regime}
    {i : ℕ} {hi : b.plan.threshold ≤ i}
    {P : Packet a.r q.E q.D z.B (OrdinaryLevels.refineOpens q.Xp q.Hl (q.U₀ j)).W
      q.t i (q.w j).w.q}
    (Ce : ∀ l : P.Label, MarkedCentres.Centre P l q.Hl)
    (pts : SeedPoints Ls m₀.site.patch m₀.site.right m₀.site.Y a.r P Ce m₀.site.R₀'
      m₀.site.ε m₀.site.δ' F.frames (fun _ => 1) (fun _ => le_rfl)
      (SeedFrames.bottomProduct F.frames 1).val)
    (ν : Request (2 * f.π.a) a.d) (alt : b.plan.Active),
      Option (AssignedPage columns ×
        PhysicalAt m₀ ins ξc (pl := b) (hi := hi) (rq := ν) (alt := alt) Ce pts)

set_option maxHeartbeats 400000 in
/-- The part specified by the plan and translated graph. Supply the
registration of all edges of this very plan, the hot openings and the
inclusion of the ordered feet of each displayed composite. -/
abbrev PageOrigin :=
  ∀ {i : ℕ},
    Ls.RegisteredFrames F.frames (fun _ => ins.top i)
        ((Ls.family F.frames).orderUpTo (ins.top i))
        (Ls.dvd_orderUpTo F.frames (fun _ => ins.top i)
          (top := ins.top i) (fun _ => le_rfl)) →
    AssignedPage columns →
    ∀ {M : Type} [Fintype M] {ι : M → Type} [∀ j, Finite (ι j)]
      {κ J₀ ε : ℝ} (v₀ : Moving ι κ J₀ ε),
      (∀ t, Ls.BeltSource F.frames (fun _ => ins.top i) 1
        (SeedEstimates.band ι v₀.p t)) → Prop

variable (book : Assignments m₀ ins columns ξc)
    (origin : PageOrigin (F := F) ins columns)

set_option maxHeartbeats 400000 in
/-- The receipt uses the chosen pattern, probe and moving blocks. Its
physical projection includes the reset on every original ordinal. At
both lists each column is computed in the corresponding registered
frame. All clauses use a single reference ticket. -/
def checkAssignment : PageTest m₀ ins ξc refs :=
  fun {j b i hi P} Ce pts {_T _η _n _j₀ ν alt} bs rc ac =>
    let p₀ := refs.reference j i rc.late rc.ready
    ∃ page : AssignedPage columns,
      book (b := b) (hi := hi) Ce pts ν alt =
        some (page, physical m₀ ins ξc Ce pts bs refs rc ac) ∧
      page.Names bs.v ∧ origin (i := i) p₀ page bs.v rc.sources ∧
      (∀ l m, p₀.TableAt (v := bs.v) rc.sources (rc.registered.arc l m)) ∧
      (∀ l m, p₀.TableAt (v := bs.v) rc.sources (rc.registered.common l m))


variable {j : ℕ} {pl : PreparedPlan a.r q.E z.B q.t (q.w j) v.regime}
    {i : ℕ} {hi : pl.plan.threshold ≤ i}
    {P : Packet a.r q.E q.D z.B (OrdinaryLevels.refineOpens q.Xp q.Hl (q.U₀ j)).W
      q.t i (q.w j).w.q}
    {Ce : ∀ l : P.Label, MarkedCentres.Centre P l q.Hl}
    {pts : SeedPoints Ls m₀.site.patch m₀.site.right m₀.site.Y a.r P Ce m₀.site.R₀'
      m₀.site.ε m₀.site.δ' F.frames (fun _ => 1) (fun _ => le_rfl)
      (SeedFrames.bottomProduct F.frames 1).val}
    {T₀ : Prescriptions (2 * f.π.a) a.d pl.plan.Active} {η : ℝ} {n j₀ : ℕ}
    {rq : Request (2 * f.π.a) a.d} {alt : pl.plan.Active}
    {bs : IssuedBelts pl hi P T₀ η (Division.Slots e.Y e.Y f.π.a) ins.r₀
      (TorusLevels.ruleCharge m₀.site.Q).value n j₀ rq alt}
    {rc : Receipt m₀ ins ξc Ce pts bs refs} {ac : ArcActions m₀ ins bs}

set_option maxHeartbeats 400000 in
/-- At a measured mark recover the actual probe and pattern on both
lists. A later replica can use the same assignment because the lookup
key has neither a terminal index nor a length. -/
theorem assigned_rows (check : checkAssignment m₀ ins columns ξc refs book origin Ce pts bs rc ac) :
    ∃ page : AssignedPage columns,
      book (b := pl) (hi := hi) Ce pts rq alt =
        some (page, physical m₀ ins ξc Ce pts bs refs rc ac) ∧
      (∀ l m, page.OnRow ((bs.lead l).p m)) ∧
      (∀ l m, page.OnRow ((bs.inside l).p m)) := by
  obtain ⟨page, fixed, same, _⟩ := check
  exact ⟨page, fixed, fun _ _ => same.on_row _, fun _ _ => same.on_row _⟩

end HReading
end Coverage
end
end SectionConjecture.LogBound.TorusSelection
