import SectionConjecture.LogBound.TorusSelection.BeltOffers

/-!
# Choose the planted order from a uniform physical issue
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

variable (refs : References m₀ ins)

set_option genInjectivity false in
set_option genSizeOfSpec false in
/-- The data written on the arc before repeating a mark in the window.
They are indexed by the ordinal, without any replica or length parameter. -/
structure ArcList {Sd : Type} {hall : Sd → MarkedSystems.Hall}
    (frames : ∀ t, MarkedCharts.SeedFrames (hall t)) (levels : Sd → ℕ)
    {B : Type} [Fintype B] {ι : B → Type} [∀ t, Finite (ι t)]
    {κ J α : ℝ} (moving : Moving ι κ J α) (Δ : Type) (slots marks : ℕ) where
  Y : Type
  [vars : Fintype Y]
  L : Type
  [field : Field L]
  [number : NumberField L]
  φ : L →+* qbar
  depth : Y → ℕ+
  S : Y → ℝ
  ax : Bool ↪ Y
  ξ : Bool ↪ Y
  slot : Y ↪ Fin slots
  wind : Y → ℕ+
  shift : Y → Circle
  order : PriceChange.RoleSlots.Arc Δ ≃ Y
  p : Fin marks → HRead moving
  b : ∀ h, (p h).moving.Chart Y
  ticket : ∀ h, HRead.Registered frames levels (v := moving) (Y := Y) ⟨p h, b h⟩
  reset : Fin marks → Equiv.Perm moving.Y

set_option genInjectivity false in
set_option genSizeOfSpec false in
set_option maxHeartbeats 400000 in
/-- Read out the source, incidences, routing and marked orders before
choosing digits or a window. At construction use the one moving page
of the plan, the product pool, and the original label orders. -/
structure PhysicalIssue (labels : Type) (marks : labels → ℕ)
    (Δ : Type) (o d r₀ : ℕ) (exponent charge : ℝ) (κ : ℝ)
    (level : ℕ) (lines : SeedLines r) (frames : ∀ t, MarkedCharts.SeedFrames (lines.line t).cage.W) where
  B : Type
  [finiteB : Fintype B]
  ι : B → Type
  [finiteI : ∀ t, Finite (ι t)]
  J : ℝ
  α : ℝ
  η : ℝ
  η' : ℝ
  moving : Moving ι κ J α
  scalar : SeedEstimates.Program κ η' J α
  axes : BeltAxes Δ o d r₀ exponent charge
  sources : ∀ j, lines.BeltSource frames (fun _ => level) 1
    (SeedEstimates.band ι moving.p j)
  list : ∀ l, ArcList frames (fun _ => level) moving Δ (o + d) (marks l)

set_option quotPrecheck false in
local notation "issue₁" =>
  PhysicalIssue P.Label (fun l => (ordA l).marks) Δ₁
    (pl.plan.params i P).ordinary (pl.plan.params i P).privateDim ins.r₀
    alt.1.val.val.1 (TorusLevels.ruleCharge m₀.site.Q).value (a.r.round.k i : ℝ)
    (ins.top i) Ls F.frames

/-- The order before introducing any terminal index. -/
abbrev PhysicalAt := issue₁

set_option maxHeartbeats 400000 in
/-- Forget the window using the *inverse* receipt order on each label.
In particular the table, port and reset are all looked up at one index. -/
def physical (rc : Receipt m₀ ins ξc Ce pts b₁ refs) (ac : ArcActions m₀ ins b₁) :
    issue₁ where
  B := b₁.B₀
  finiteB := b₁.finiteB
  ι := b₁.ι₁
  finiteI := b₁.finiteI
  J := b₁.J₀
  α := b₁.α₀
  η := b₁.η
  η' := b₁.η'
  moving := b₁.v
  scalar := b₁.s₀
  axes := b₁.axes
  sources := rc.sources
  list l :=
    let A := b₁.lead l
    let index := (rc.order.arc l).symm
    { Y := A.Y, vars := A.vars, L := A.L, field := A.field, number := A.number,
      φ := A.φ, depth := A.depth, S := A.S, ax := A.ax, ξ := A.ξ,
      slot := A.slot, wind := A.wind, shift := A.shift, order := (b₁.arc l).order,
      p := fun h => A.p (index h), b := fun h => A.b (index h),
      ticket := fun h => rc.registered.arc l (index h),
      reset := fun h => ac.reset l (index h) }


namespace PhysicalIssue

variable {labels : Type} {marks : labels → ℕ} {Δ : Type} {o₁ d r₀ : ℕ}
    {exponent charge κ : ℝ} {level : ℕ}
    {frames : ∀ t, MarkedCharts.SeedFrames (Ls.line t).cage.W}
    (x y : PhysicalIssue labels marks Δ o₁ d r₀ exponent charge κ level Ls frames)

/-- Projection at a single label in physical order. -/
def SameList (l : labels) : Prop :=
  let A := x.list l
  let A₀ := y.list l
  A.Y = A₀.Y ∧ HEq A.vars A₀.vars ∧
  A.L = A₀.L ∧ HEq A.field A₀.field ∧ HEq A.number A₀.number ∧
  HEq A.φ A₀.φ ∧ HEq A.depth A₀.depth ∧ HEq A.S A₀.S ∧
  HEq A.ax A₀.ax ∧ HEq A.ξ A₀.ξ ∧ HEq A.slot A₀.slot ∧
  HEq A.wind A₀.wind ∧ HEq A.shift A₀.shift ∧ HEq A.order A₀.order ∧
  ∀ h, HEq (A.p h) (A₀.p h) ∧ HEq (A.b h) (A₀.b h) ∧
    HEq (A.ticket h) (A₀.ticket h) ∧ HEq (A.reset h) (A₀.reset h)

/-- The source and the projections consumed by the experiment. -/
def Agrees : Prop :=
  x.J = y.J ∧ x.α = y.α ∧ x.η = y.η ∧ x.η' = y.η' ∧
  x.B = y.B ∧ HEq x.finiteB y.finiteB ∧ HEq x.ι y.ι ∧
  HEq x.moving y.moving ∧ HEq x.scalar y.scalar ∧
  x.axes = y.axes ∧ HEq x.sources y.sources ∧ ∀ l, x.SameList y l

variable {x y}

theorem agrees_of_eq (same : x = y) : x.Agrees y := by
  subst y
  exact ⟨rfl, rfl, rfl, rfl, rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl, rfl, HEq.rfl,
    fun _ => ⟨rfl, HEq.rfl, rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl,
      HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl,
      fun _ => ⟨HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩⟩⟩

end PhysicalIssue

set_option maxHeartbeats 400000 in
/-- Any two realizations of one physical order restrict to each other,
including all repeats, even with different replica lengths. -/
theorem restricts_of_physical (root : ArcPrototype m₀ ins ξc (hi := hi) Ce pts refs rq alt)
    (rc : Receipt m₀ ins ξc Ce pts b₁ refs) (ac : ArcActions m₀ ins b₁)
    (same : physical m₀ ins ξc Ce pts b₁ refs rc ac =
      physical m₀ ins ξc Ce pts root.belts refs root.receipt root.actions) :
    Restricts m₀ ins ξc Ce pts b₁ refs root rc ac := by
  exact PhysicalIssue.agrees_of_eq same

set_option maxHeartbeats 400000 in
/-- The belt producer fixes the physical data once. At each replica
it issues the two lists, in the original order, with its own digits and
terminal units. A single receipt both pays and realizes the fixed data.
The registered table at each mark is part of this equality. -/
def PhysicalOffersAt (lifts : ℕ+) (install : PageTest m₀ ins ξc refs) (j i : ℕ) : Prop :=
  ∀ w₀ G₁ (b : PreparedPlan a.r q.E z.B q.t (q.w j) v.regime),
    w₀.OnPacket (ins.books j) G₁ b → ins.Prepared j w₀ G₁ b →
    ∀ (hi : b.plan.threshold ≤ i), m₀.site.Ready q j i ∧ ins.InDiscs m₀.seed_discs.choose i →
    MarkedLimits.Accurate a.r q.D b.plan.watch i →
    ∀ (P : Packet a.r q.E q.D z.B (OrdinaryLevels.refineOpens q.Xp q.Hl (q.U₀ j)).W
      q.t i (q.w j).w.q) (Ce : ∀ l : P.Label, MarkedCentres.Centre P l q.Hl)
      (pts : SeedPoints Ls m₀.site.patch m₀.site.right m₀.site.Y a.r P Ce m₀.site.R₀'
        m₀.site.ε m₀.site.δ' F.frames (fun _ => 1) (fun _ => le_rfl)
        (SeedFrames.bottomProduct F.frames 1).val),
      let spread := seedSpreadFrames F b (ins.books j) (ins.pick j b.plan i hi P)
        (fun _ _ _ => ins.top i) (ins.top i) (fun _ _ _ => le_rfl) ξc
      let T := (spread.generic.table lifts).prescription
      ∃ fixed : ∀ (ν : Request (2 * f.π.a) a.d) (alt : b.plan.Active),
          PhysicalAt m₀ ins ξc (pl := b) (hi := hi) (rq := ν) (alt := alt) Ce pts,
      ∀ j₀ ν alt, ∃ (d : BeforeLength (a.r.round.k i : ℝ)) (U₁ U₂ U₃ : P.Label → ℝ),
        ∀ᶠ n in atTop, ∀ hn : rawStart b hi P T j₀ ≤ n,
          ∃ (bs : IssuedBelts b hi P T (z.δ / 100) (Division.Slots e.Y e.Y f.π.a) ins.r₀
              (TorusLevels.ruleCharge m₀.site.Q).value n j₀ ν alt)
            (rc : Receipt m₀ ins ξc Ce pts bs refs) (ac : ArcActions m₀ ins bs),
            install Ce pts bs rc ac ∧
            physical m₀ ins ξc Ce pts bs refs rc ac = fixed ν alt ∧
            Controlled m₀ ins ξc refs Ce pts bs rc d ∧
            ∀ ℓ, Nonempty (bs.Charges hn ℓ (G₁ i) (U₁ ℓ) (U₂ ℓ) (U₃ ℓ))

set_option maxHeartbeats 400000 in
/-- Choose a format for the planted reading at level zero. Every new
replica then agrees at each marked ordinal by the projection of its
physical issue, independently of the number of terminal windows. -/
theorem offers_of_physical (lifts : ℕ+) (install : PageTest m₀ ins ξc refs)
    {j i : ℕ} (issue : PhysicalOffersAt m₀ ins ξc refs lifts install j i) :
    OffersAt m₀ ins ξc refs lifts install j i := by
  classical
  intro w₀ G₁ b packet prepared hi stage accurate P Ce pts spread T
  obtain ⟨fixed, realize⟩ := issue w₀ G₁ b packet prepared hi stage accurate P Ce pts
  have exists_rep : ∀ ν alt, ∃ root : ArcPrototype m₀ ins ξc
        (pl := b) (hi := hi) Ce pts refs ν alt,
      install Ce pts root.belts root.receipt root.actions ∧
      physical m₀ ins ξc Ce pts root.belts refs root.receipt root.actions = fixed ν alt := by
    intro ν alt
    obtain ⟨_, _, _, _, tail⟩ := realize 0 ν alt
    obtain ⟨n, use, hn⟩ := (tail.and (eventually_ge_atTop (rawStart b hi P T 0))).exists
    obtain ⟨bs, rc, ac, page, eq, _⟩ := use hn
    exact ⟨⟨0, n, T, bs, rc, ac⟩, page, eq⟩
  choose arc page same using exists_rep
  refine ⟨⟨arc, page⟩, ?_⟩
  intro j₀ ν alt
  obtain ⟨d, U₁, U₂, U₃, tail⟩ := realize j₀ ν alt
  refine ⟨d, U₁, U₂, U₃, ?_⟩
  filter_upwards [tail] with n use hn
  obtain ⟨bs, rc, ac, checkPage, eq, paid⟩ := use hn
  exact ⟨bs, rc, ac, checkPage,
    restricts_of_physical m₀ ins ξc Ce pts bs refs (arc ν alt) rc ac
      (eq.trans (same ν alt).symm), paid⟩

end HReading
end Coverage
end
end SectionConjecture.LogBound.TorusSelection
