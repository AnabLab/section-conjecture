import SectionConjecture.LogBound.PriceChange.OriginalTable
import SectionConjecture.LogBound.TorusSelection.PacketDays
import SectionConjecture.LogBound.TorusLevels.IssuedBelts
import SectionConjecture.LogBound.TraceCharts.RegisteredReference
import SectionConjecture.LogBound.TraceCharts.OrderedReading
import SectionConjecture.LogBound.PriceChange.TicketPorts
import SectionConjecture.LogBound.TraceCharts.SeedIssueOrder

/-!
# What the two H banks record at the packet

Trmark 189–220 and trmean 191–273. The two lists use the same walk,
reference and normalization. Keep their orders at the given packet
points, before a later event chooses a pairing. Store the window as
well as the marking of each physical row.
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

variable (ξc : r.P.Cover Bᵣ.ring →+* ℂ)
    {j : ℕ} {pl : PreparedPlan a.r q.E z.B q.t (q.w j) v.regime}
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
local notation "pairing" => pts.2.2.2.2.2
set_option quotPrecheck false in
local notation "Z₁" => (pairing).1
set_option quotPrecheck false in
local notation "iz₁" => (pairing).2.1
set_option quotPrecheck false in
local notation "baseA" => (pairing).2.2.1
set_option quotPrecheck false in
local notation "baseB" => (pairing).2.2.2.1
set_option quotPrecheck false in
local notation "twist" => pts.1.toRingEquiv.toRingHom
set_option quotPrecheck false in
local notation "href" => pts.2.2.2.1
local notation "ord₁" l:max =>
  issueOrder Ls (fun _ _ => F.frames) (fun _ _ => levels₁) (fun _ _ => order₁)
    (fun _ _ => dvd₁) five₁ ξc rq alt (Z₁ l) (fun _ => 0) hk₁ (iz₁ l)
local notation "win₁" l:max =>
  issueWindows Ls (fun _ _ => F.frames) (fun _ _ => levels₁) (fun _ _ => order₁)
    (fun _ _ => dvd₁) five₁ ξc rq alt (Z₁ l) (fun _ => 0) hk₁ (iz₁ l) b₁.w₀
local notation "ordA" l:max => (ord₁ l) (baseA l)
local notation "ordB" l:max => (ord₁ l) (baseB l)
local notation "cnt₁" => sheetCount Ls F.frames levels₁ order₁ dvd₁ b₁.w₀
set_option quotPrecheck false in
local notation "len₁" =>
  (pl.plan.issuedCounts P hi (pl.calendar i hi) (T₀.instructions 0)).len n j₀ rq alt
local notation "ys₀" => m₀.site.S.b
set_option quotPrecheck false in
local notation "inc₁" =>
  (fun j : (ys₀).J => Sum.inr (Sum.inl ((ys₀).index j) : Δ₁))
set_option quotPrecheck false in
local notation "free₁" =>
  (fun j : (ys₀).J => wire_free (Sum.inl ((ys₀).index j) : Δ₁))
local notation "argsR" => m₀.site.right.r ∘ m₀.site.right.coord
local notation "incl" => fromCover m₀.site.patch.plus.toRingHom cover

open Schanuel Presentation
open OAI.Analysis.Harmonic
open scoped Alphabet Grid
attribute [local instance] beltGateSky

set_option maxHeartbeats 400000 in
set_option genInjectivity false in
set_option genSizeOfSpec false in
/-- The two ordinal maps on the original labels of the packet. Each map
preserves the fastest coordinate, even when two tickets have equal tags. -/
structure InOrder where
  size : len₁ = cnt₁
  arc : ∀ l, (b₁.lead l).A ≃ Fin (ordA l).marks
  common : ∀ l, (b₁.inside l).A ≃ Fin (ordB l).marks
  first : ∀ l i,
    (arc l ((b₁.lead l).order i).1, ((b₁.lead l).order i).2) =
      (win₁ l) (baseA l) (finCongr size i)
  second : ∀ l i,
    (common l ((b₁.inside l).order i).1, ((b₁.inside l).order i).2) =
      (win₁ l) (baseB l) (finCongr size i)

local notation "clock₁" => b₁.axes.ord.extra (Δ := Δ₁)
local notation "mesh₁" => b₁.axes.ord.common ∘ (wire (Δ := Δ₁))
set_option quotPrecheck false in
local notation "inputA" =>
  (arcInputs m₀.site.Y (a.r.level i) (a.r.round.k i) (E₀ := ⊤)
    (fun _ => IntermediateField.mem_top) clock₁ mesh₁ none (designated ys₀)
    inc₁ (b' := wireAxes) free₁).transport twist
local notation "inputB" => Axes.common (d := wireAxes) (⊤ : IntermediateField ℚ qbar)
  mesh₁ inc₁ free₁

set_option maxHeartbeats 400000 in
/-- The same family of sources produces the two rows before a success is
observed. At the common lift use the reference point of this receipt,
even if the event will pair that lift with a different arc lift. -/
def Rows (order : InOrder m₀ ins ξc Ce pts b₁)
    (rule : Ls.TicketInstruction F.frames (fun _ => ins.top i)
      ((Ls.family F.frames).orderUpTo (ins.top i))
      (Ls.dvd_orderUpTo F.frames (fun _ => ins.top i) (top := ins.top i) (fun _ => le_rfl)))
    (src : ∀ j, Ls.BeltSource F.frames (fun _ => ins.top i) 1
      (SeedEstimates.band b₁.ι₁ b₁.v.p j)) : Prop :=
  let := coverAlgebra m₀.site.patch cover (argsR)
  ∀ l,
    let A := b₁.lead l
    let B := b₁.inside l
    let φ := (Ce l).ext.toQ
    ∃ (σA σB : qbar →+* ℂ) (θA : A.Y → Circle) (θB : B.Y → Circle)
      (brA brB : PrescribedBranch ℂ),
      b₁.axes.ord.em = brA.d ∧ b₁.axes.ord.em = brB.d ∧
      (∀ j : A.A, let pos := order.arc l j
        OrderedReading b₁.v src rule.shift
          (orderedSheet (D := tower) (N := cover) _ φ (ordA l) pos) le_rfl
          (arcLift (B := m₀.site.patch) m₀.site.right.etale φ (baseA l ((ordA l).lift pos)))
          incl inputA (b₁.arc l).leadPort ⟨A.p j, A.b j⟩ A.depth A.S A.ax brA σA θA) ∧
      (∀ j : B.A, let pos := order.common l j
        let o := baseB l ((ordB l).lift pos)
        OrderedReading b₁.v src rule.shift
          (orderedSheet (D := tower) (N := cover) _ φ (ordB l) pos) le_rfl
          (commonLift (B := m₀.site.patch) m₀.site.right.etale ((twist).comp ((href l).choose o)))
          incl inputB (wire.trans (b₁.common l).view.port)
          ⟨B.p j, B.b j⟩ B.depth B.S B.ax brB σB θB)

/-- Choose the registered reference once at every sufficiently late stage.
The lower bound on the stage permits the levels required by all the
arrows. It precedes the choice of packet, positions and event pairings. -/
structure References where
  start : ℕ → ℕ
  reference : ∀ j i, start j ≤ i → m₀.site.Ready q j i → Ls.RegisteredFrames F.frames
    (fun _ => ins.top i) ((Ls.family F.frames).orderUpTo (ins.top i))
    (Ls.dvd_orderUpTo F.frames (fun _ => ins.top i) (top := ins.top i) (fun _ => le_rfl))

variable (refs : References m₀ ins)

set_option maxHeartbeats 400000 in
set_option genInjectivity false in
set_option genSizeOfSpec false in
/-- The original two lists, with their preassigned common instruction.
The timing and design belong to the original label and raw length. -/
structure Receipt where
  late : refs.start j ≤ i
  ready : m₀.site.Ready q j i
  height : b₁.m₀ = j₀ + 3
  window : b₁.w₀ = (((pl.calendar i hi alt.1).raw j₀).window n : ℕ)
  order : InOrder m₀ ins ξc Ce pts b₁
  registered : b₁.Registered F.frames (fun _ => ins.top i)
  /-- Keep the actual base and deck comparisons for the hot opening. -/
  originalArc : ∀ l m, (registered.arc l m).Original
  originalCommon : ∀ l m, (registered.common l m).Original
  sources : ∀ j, Ls.BeltSource F.frames (fun _ => ins.top i) 1
    (SeedEstimates.band b₁.ι₁ b₁.v.p j)
  /-- The original line of each occupied bin is the issue source at
  every one of its occurrences in the plan. -/
  lineArc : ∀ l m (t : b₁.B₀ × Fin b₁.v.N), (registered.arc l m).line t.1 = (sources t).i
  lineCommon : ∀ l m (t : b₁.B₀ × Fin b₁.v.N), (registered.common l m).line t.1 = (sources t).i
  start : ∀ j, (sources j).g ((sources j).pr 0) = 1
  rows : Rows m₀ ins ξc Ce pts b₁ order (refs.reference j i late ready).instruction.rule sources

set_option maxHeartbeats 400000 in
/-- The record of a day is at the centres of this packet. It gives back
the actual rows and charts before fitting and compiling the programs. -/
def record : DayRecord m₀ ins :=
  fun _ pl _ hi P Ce pts {T η n j₀ ν alt} day =>
    ∃ b : IssuedBelts pl hi P T η (Division.Slots e.Y e.Y f.π.a) ins.r₀
        (TorusLevels.ruleCharge m₀.site.Q).value n j₀ ν alt,
      b.day = day ∧ Nonempty (Receipt m₀ ins ξc Ce pts b refs)

set_option maxHeartbeats 400000 in
/-- Read the physical positions of the packet. The caller may now
specialize the first argument to the image of the second under the
event permutation. The common lift still uses the original reference. -/
theorem Receipt.at_windows (rc : Receipt m₀ ins ξc Ce pts b₁ refs) (l : P.Label)
    (ia ic : Fin len₁) :
    let := coverAlgebra m₀.site.patch cover (argsR)
    let A := b₁.lead l
    let B := b₁.inside l
    let ra := (A.order ia).1
    let rb := (B.order ic).1
    let posA := ((win₁ l) (baseA l) (finCongr rc.order.size ia)).1
    let posB := ((win₁ l) (baseB l) (finCongr rc.order.size ic)).1
    let o := baseB l ((ordB l).lift posB)
    let φ := (Ce l).ext.toQ
    let δ := (refs.reference j i rc.late rc.ready).instruction.rule.shift
    ∃ (σA σB : qbar →+* ℂ) (θA : A.Y → Circle) (θB : B.Y → Circle)
      (brA brB : PrescribedBranch ℂ),
      b₁.axes.ord.em = brA.d ∧ b₁.axes.ord.em = brB.d ∧
      OrderedReading b₁.v rc.sources δ
        (orderedSheet (D := tower) (N := cover) _ φ (ordA l) posA) le_rfl
        (arcLift (B := m₀.site.patch) m₀.site.right.etale φ (baseA l ((ordA l).lift posA)))
        incl inputA (b₁.arc l).leadPort ⟨A.p ra, A.b ra⟩ A.depth A.S A.ax brA σA θA ∧
      OrderedReading b₁.v rc.sources δ
        (orderedSheet (D := tower) (N := cover) _ φ (ordB l) posB) le_rfl
        (commonLift (B := m₀.site.patch) m₀.site.right.etale ((twist).comp ((href l).choose o)))
        incl inputB (wire.trans (b₁.common l).view.port)
        ⟨B.p rb, B.b rb⟩ B.depth B.S B.ax brB σB θB := by
  obtain ⟨σA, σB, θA, θB, brA, brB, eA, eB, arc, common⟩ := rc.rows l
  refine ⟨σA, σB, θA, θB, brA, brB, eA, eB, ?_, ?_⟩
  · have idx := congrArg Prod.fst (rc.order.first l ia)
    rw [← idx]
    exact arc _
  · have idx := congrArg Prod.fst (rc.order.second l ic)
    rw [← idx]
    exact common _

end HReading
end Coverage
end
end SectionConjecture.LogBound.TorusSelection
