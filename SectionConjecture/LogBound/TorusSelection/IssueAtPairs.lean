import SectionConjecture.LogBound.TorusSelection.IssuePair

/-!
# The H issue from a family of issues and their replay

`issueAt_of_pairs`: a family of issues (`TorusSelection/IssuePair.lean`) with a
registered issue at every admitted stage and the replay of each issue gives
`HReading.IssueAt` for the page assignment read from the issues.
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

local notation "Δ₁" => Division.Slots e.Y e.Y f.π.a

attribute [local instance] PhysicalIssue.finiteB PhysicalIssue.finiteI

variable (lifts : ℕ+) {Fare : ℝ → Type 1} (invoice : PaymentTest m₀ ins ξc refs Fare)
    (origin : PageOrigin (F := F) ins columns) (trial : PageTest m₀ ins ξc refs)

set_option maxHeartbeats 400000 in
set_option hygiene false in
set_option quotPrecheck false in
/- The type of a family of issues: an issue at some packets, requests and alternatives
(those of the admitted stages), and none at the others. -/
local notation "Pairs" => ∀ {j : ℕ} {b : PreparedPlan a.r q.E z.B q.t (q.w j) v.regime}
      {i : ℕ} {hi : b.plan.threshold ≤ i}
      {P : Packet a.r q.E q.D z.B (OrdinaryLevels.refineOpens q.Xp q.Hl (q.U₀ j)).W
        q.t i (q.w j).w.q}
      (Ce : ∀ l : P.Label, MarkedCentres.Centre P l q.Hl)
      (pts : SeedPoints Ls m₀.site.patch m₀.site.right m₀.site.Y a.r P Ce m₀.site.R₀'
        m₀.site.ε m₀.site.δ' F.frames (fun _ => 1) (fun _ => le_rfl)
        (SeedFrames.bottomProduct F.frames 1).val)
      (ν : Request (2 * f.π.a) a.d) (alt : b.plan.Active),
      Option (IssuePair m₀ ins columns ξc (pl := b) (hi := hi) Ce pts (rq := ν) (alt := alt))

variable (Inputs : ∀ {j : ℕ} {b : PreparedPlan a.r q.E z.B q.t (q.w j) v.regime}
      {i : ℕ} {hi : b.plan.threshold ≤ i}
      {P : Packet a.r q.E q.D z.B (OrdinaryLevels.refineOpens q.Xp q.Hl (q.U₀ j)).W
        q.t i (q.w j).w.q}
      {Ce : ∀ l : P.Label, MarkedCentres.Centre P l q.Hl}
      {pts : SeedPoints Ls m₀.site.patch m₀.site.right m₀.site.Y a.r P Ce m₀.site.R₀'
        m₀.site.ε m₀.site.δ' F.frames (fun _ => 1) (fun _ => le_rfl)
        (SeedFrames.bottomProduct F.frames 1).val}
      {ν : Request (2 * f.π.a) a.d} {alt : b.plan.Active},
      IssuePair m₀ ins columns ξc (pl := b) (hi := hi) Ce pts (rq := ν) (alt := alt) → Prop)

set_option maxHeartbeats 400000 in
/-- The page assignment read from the issues at an issued packet. -/
theorem bookOf_of_some (pairs : Pairs)
    {pr : IssuePair m₀ ins columns ξc (pl := pl) (hi := hi) Ce pts (rq := rq) (alt := alt)}
    (hpr : pairs (hi := hi) Ce pts rq alt = some pr) :
    bookOf m₀ ins columns ξc pairs (hi := hi) Ce pts rq alt =
      some (pr.page, pr.pair.toPhysicalIssue) :=
  congrArg (Option.map _) hpr


set_option maxHeartbeats 400000 in
/-- The page check of a replayed day of a registered issue: the page of the issue,
read from the family, with the registration transported to the day's receipt. -/
theorem checkAssignment_of_registered (pairs : Pairs)
    (pr : IssuePair m₀ ins columns ξc (pl := pl) (hi := hi) Ce pts (rq := rq) (alt := alt))
    (hpr : pairs (hi := hi) Ce pts rq alt = some pr)
    (reg : ∀ (late : refs.start j ≤ i) (ready : m₀.site.Ready q j i),
      pr.Registered origin (refs.reference j i late ready))
    {Tp : Prescriptions (2 * f.π.a) a.d pl.plan.Active} {ηp : ℝ} {np jp : ℕ}
    (bs : IssuedBelts pl hi P Tp ηp Δ₁ ins.r₀ (TorusLevels.ruleCharge m₀.site.Q).value np jp
      rq alt)
    (rc : Receipt m₀ ins ξc Ce pts bs refs) (ac : ArcActions m₀ ins bs)
    (same : pairPhysical m₀ ins ξc refs Ce pts bs rc ac = pr.pair) :
    checkAssignment m₀ ins columns ξc refs (bookOf m₀ ins columns ξc pairs) origin
      Ce pts bs rc ac := by
  obtain ⟨page, pair⟩ := pr
  subst same
  have r := reg rc.late.down rc.ready.down
  refine ⟨page, ?_, r.1, r.2.1, fun l m => ?_, fun l m => ?_⟩
  · exact bookOf_of_some m₀ ins columns ξc Ce pts pairs hpr
  · exact Eq.subst (motive := fun x => (refs.reference j i rc.late.down rc.ready.down).TableAt
      (v := bs.v) rc.sources (rc.registered.arc l x))
      ((rc.order.arc l).symm_apply_apply m) (r.2.2.1 l (rc.order.arc l m))
  · exact Eq.subst (motive := fun x => (refs.reference j i rc.late.down rc.ready.down).TableAt
      (v := bs.v) rc.sources (rc.registered.common l x))
      ((rc.order.common l).symm_apply_apply m) (r.2.2.2 l (rc.order.common l m))

set_option maxHeartbeats 400000 in
/-- **The H issue from the issues and their replay** (trchoice 371–425, trmark
298–332). Take a family of issues which has a registered issue with the inputs `Inputs`
at every admitted stage, and the replay of every issue with these inputs. Then `IssueAt`
holds for the page assignment read from the issues, with the physical issue of each
issue, and the installation test is the page assignment together with the trial test. -/
theorem issueAt_of_pairs (pairs : Pairs) {j i : ℕ}
    (admitted : IssueAdmitted m₀ ins columns ξc refs origin Inputs pairs j i)
    (replay : IssueReplay m₀ ins columns ξc refs lifts invoice trial Inputs j i) :
    IssueAt m₀ ins ξc refs lifts (checkedAssignment m₀ ins columns ξc refs origin trial pairs)
      invoice j i := by
  -- Work in progress: the proof below times out (decl-level `whnf`, 400000
  -- heartbeats) somewhere between the first `refine` and `obtain ⟨pk, …⟩ := day hn`;
  -- the steps up to the first `refine` pass. See PR #5716.
  --   intro w₀ G₁ b packet prepared hi stage accurate P Ce pts spread T
  --   choose pr hpr reg inp using admitted w₀ G₁ b packet prepared hi stage accurate P Ce pts
  --   refine ⟨fun ν alt => (pr ν alt).pair.toPhysicalIssue, fun j₀ ν alt => ?_⟩
  --   obtain ⟨d, prices, tail⟩ :=
  --     replay w₀ G₁ b packet prepared hi stage accurate P Ce pts j₀ ν alt (pr ν alt) (inp ν alt)
  --   refine ⟨d, prices, tail.mono fun n day hn => ?_⟩
  --   obtain ⟨pk, ctrl, bill, tri⟩ := day hn
  --   exact ⟨pk.bs, pk.rc, pk.ac, ⟨checkAssignment_of_registered (pairs := pairs)
  --     (pr := pr ν alt) (hpr := hpr ν alt) (reg := reg ν alt) (bs := pk.bs) (rc := pk.rc)
  --     (ac := pk.ac) (same := pk.same) .., tri⟩,
  --     congrArg PhysicalPair.toPhysicalIssue pk.same, ctrl, bill⟩
  sorry

end HReading
end Coverage
end
end SectionConjecture.LogBound.TorusSelection
