import SectionConjecture.LogBound.TorusSelection.IssuePair

/-!
# The H readings before the number of windows is known

Trchoice 371–425, trmark 298–332. Record the two ordered lists of
the issue on the two actual lifts. Their field, arithmetic slots,
ports, translations and scalar bill precede replication. At replay
the ordinals are the first coordinates of the window orders.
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

local notation "Δ₁" => Division.Slots e.Y e.Y f.π.a
local notation "levels₁" => (fun _ : ϑ => ins.top i)
set_option quotPrecheck false in
local notation "order₁" => (Ls.family F.frames).orderUpTo (ins.top i)
local notation "dvd₁" =>
  Ls.dvd_orderUpTo F.frames levels₁ (top := ins.top i) (fun _ => le_rfl)
set_option quotPrecheck false in
local notation "ordA" l:max => marksLeft (pl := pl) (hi := hi) (rq := rq) (alt := alt) m₀ ins ξc Ce pts l
set_option quotPrecheck false in
local notation "ordB" l:max => marksRight (pl := pl) (hi := hi) (rq := rq) (alt := alt) m₀ ins ξc Ce pts l

open InternalSheets Circuit HodgeBounds.DiagramBounds
open Seating Arena SeedCompilation Adapter Construction Schanuel.ThermalPrice

attribute [local instance] PhysicalIssue.finiteB PhysicalIssue.finiteI
  ArcList.vars ArcList.field ArcList.number CommonList.vars CommonList.field CommonList.number

namespace IssuePair

variable {m₀ ins columns ξc Ce pts}
    (pr : IssuePair m₀ ins columns ξc (pl := pl) (hi := hi) Ce pts (rq := rq) (alt := alt))

set_option quotPrecheck false in
local notation "rowPair" => pr.pair

/-- The prescribed arc inputs with the original change of embedding. -/
def originalArcInputs :=
  (arcInputs m₀.site.Y (a.r.level i) (a.r.round.k i) (E₀ := ⊤)
    (fun _ => IntermediateField.mem_top)
    (pr.pair.axes.ord.extra (Δ := (Division.Slots e.Y e.Y f.π.a)))
    (pr.pair.axes.ord.common ∘ (wire (Δ := (Division.Slots e.Y e.Y f.π.a))))
    none (designated m₀.site.S.b)
    (fun j : m₀.site.S.b.J => Sum.inr (Sum.inl (m₀.site.S.b.index j) : (Division.Slots e.Y e.Y f.π.a)))
    (b' := wireAxes)
    (fun j : m₀.site.S.b.J => wire_free (Sum.inl (m₀.site.S.b.index j) : (Division.Slots e.Y e.Y f.π.a)))).transport
      pts.1.toRingEquiv.toRingHom

/-- The prescribed common inputs on the unpermuted list. -/
def originalCommonInputs :=
  Axes.common (d := wireAxes) (⊤ : IntermediateField ℚ qbar)
    (pr.pair.axes.ord.common ∘ (wire (Δ := (Division.Slots e.Y e.Y f.π.a))))
    (fun j : m₀.site.S.b.J => Sum.inr (Sum.inl (m₀.site.S.b.index j) : (Division.Slots e.Y e.Y f.π.a)))
    (fun j : m₀.site.S.b.J => wire_free (Sum.inl (m₀.site.S.b.index j) : (Division.Slots e.Y e.Y f.π.a)))

set_option cleanup.letToHave false in
set_option maxHeartbeats 400000 in
/-- Read every ordinal at its own prescribed arc lift. -/
def arcSourceRows (rule : Ls.TicketInstruction F.frames levels₁ order₁ dvd₁)
    (l : P.Label) (br : PrescribedBranch ℂ) (σ : qbar →+* ℂ)
    (θ : ((rowPair).list l).Y → Circle) : Prop :=
  let _ := coverAlgebra m₀.site.patch (r.P.Cover Bᵣ.ring) (m₀.site.right.r ∘ m₀.site.right.coord)
  let A := (rowPair).list l
  ∀ pos : Fin (ordA l).marks,
    OrderedReading (κ := (a.r.round.k i : ℝ)) (J₀ := (rowPair).J) (ε := (rowPair).α)
      (a := Ls) (F := F.frames) (b₀ := 1) (levels := fun _ => ins.top i) (e₀ := (Ls.family F.frames).orderUpTo (ins.top i))
      (he₀ := Ls.dvd_orderUpTo F.frames (fun _ => ins.top i) (top := ins.top i) (fun _ => le_rfl))
      (B₀ := (rowPair).B) (ι₀ := (rowPair).ι) (Λ := A.Y) (k₁ := k)
      (A₁ := Pullback.Cover m₀.site.patch.plus.toRingHom (r.P.Cover Bᵣ.ring))
      (X₁ := m₀.site.S.b.J ⊕ m₀.site.S.b.J)
      (I₁ := m₀.site.S.b.J ⊕ m₀.site.S.b.J) (η := some)
      (J₁ := Option Δ₁ ⊕ Bool ⊕ Δ₁) (d₁ := wireAxes.right (Option Δ₁))
      (rowPair).moving (rowPair).sources rule.shift
      (sheetLeft (pl := pl) (hi := hi) (rq := rq) (alt := alt) m₀ ins ξc Ce pts l pos) le_rfl
      (liftLeft (pl := pl) (hi := hi) (rq := rq) (alt := alt) m₀ ins ξc Ce pts l pos)
      (fromCover m₀.site.patch.plus.toRingHom (r.P.Cover Bᵣ.ring)) pr.originalArcInputs (arcWire.trans A.order.toEmbedding)
      ⟨A.p pos, A.b pos⟩ A.depth A.S A.ax br σ θ

set_option cleanup.letToHave false in
set_option maxHeartbeats 400000 in
/-- Read every ordinal at its own prescribed common lift. -/
def commonSourceRows (rule : Ls.TicketInstruction F.frames levels₁ order₁ dvd₁)
    (l : P.Label) (br : PrescribedBranch ℂ) (σ : qbar →+* ℂ)
    (θ : ((rowPair).common l).Y → Circle) : Prop :=
  let _ := coverAlgebra m₀.site.patch (r.P.Cover Bᵣ.ring) (m₀.site.right.r ∘ m₀.site.right.coord)
  let B := (rowPair).common l
  readInOrder (κ := (a.r.round.k i : ℝ)) (J₀ := (rowPair).J) (ε := (rowPair).α)
    (a := Ls) (F := F.frames) (b₀ := 1) (levels := fun _ => ins.top i) (e₀ := (Ls.family F.frames).orderUpTo (ins.top i))
    (he₀ := Ls.dvd_orderUpTo F.frames (fun _ => ins.top i) (top := ins.top i) (fun _ => le_rfl))
    (B₀ := (rowPair).B) (ι₀ := (rowPair).ι) (Λ := B.Y) (k₁ := k)
    (A₁ := Pullback.Cover m₀.site.patch.plus.toRingHom (r.P.Cover Bᵣ.ring))
    (X₁ := m₀.site.S.b.J ⊕ m₀.site.S.b.J)
    (I₁ := m₀.site.S.b.J) (η := freeze (X := m₀.site.S.b.J) (I := m₀.site.S.b.J))
    (J₁ := Bool ⊕ Δ₁) (d₁ := wireAxes)
    (E₁ := ⊤) (A := Fin (ordB l).marks) (count := (ordB l).marks)
    (rowPair).moving (rowPair).sources rule.shift (Equiv.refl _)
      (sheetRight (pl := pl) (hi := hi) (rq := rq) (alt := alt) m₀ ins ξc Ce pts l) le_rfl
      (centreRight (pl := pl) (hi := hi) (rq := rq) (alt := alt) m₀ ins ξc Ce pts l)
      (liftRight (pl := pl) (hi := hi) (rq := rq) (alt := alt) m₀ ins ξc Ce pts l)
      (fromCover m₀.site.patch.plus.toRingHom (r.P.Cover Bᵣ.ring)) pr.originalCommonInputs (wire.trans B.order.toEmbedding)
      B.p B.b B.depth B.S B.ax br σ θ

set_option maxHeartbeats 400000 in
/-- Both ordered lists are read at their own lift in the original
receipt. The reference instruction acts on the same sources in both. -/
def SourceRows (rule : Ls.TicketInstruction F.frames levels₁ order₁ dvd₁) : Prop :=
  ∀ l,
    let A := (rowPair).list l
    let B := (rowPair).common l
    ∃ (σA σB : qbar →+* ℂ) (θA : A.Y → Circle) (θB : B.Y → Circle)
      (brA brB : PrescribedBranch ℂ),
      (rowPair).axes.ord.em = brA.d ∧ (rowPair).axes.ord.em = brB.d ∧
      pr.arcSourceRows rule l brA σA θA ∧
      pr.commonSourceRows rule l brB σB θB

set_option maxHeartbeats 400000 in
/-- The two orders are properties of the physical pair. The depth uses the
clock parameter κ and the selected mode's exponent, separately from the
parameter of the axes. No receipt or number of replicas is required. -/
structure PairRoles {labels : Type} {marks marksB : labels → ℕ}
    {Δ : Type} [Fintype Δ] {o₁ d r₀ : ℕ} {exponent charge κ : ℝ}
    {level : ℕ} {frames : ∀ t, MarkedCharts.SeedFrames (Ls.line t).cage.W}
    (pair : PhysicalPair labels marks marksB Δ o₁ d r₀ exponent charge κ level Ls frames)
    (power : ℝ) (lab : labels) : Prop where
  aMoving : ∀ x, (pair.list lab).order (shared (moving x)) = (pair.list lab).ax x
  aScalar : ∀ x, (pair.list lab).order (shared (scalar x)) = (pair.list lab).ξ x
  aDegree : ∀ x, (pair.list lab).depth ((pair.list lab).order x) = pair.axes.ord.arc x
  aDepth : ∀ x, (pair.list lab).S ((pair.list lab).order x) = pair.axes.dep.arc κ power x
  aSlot : ∀ x, (pair.list lab).slot ((pair.list lab).order x) = pair.axes.layout.arc x
  aWind : ∀ x, (pair.list lab).wind ((pair.list lab).order x) = pair.axes.wind x
  aPhase : ∀ x, (pair.list lab).shift ((pair.list lab).order x) = pair.axes.shift x
  bMoving : ∀ x, (pair.common lab).order (moving x) = (pair.common lab).ax x
  bScalar : ∀ x, (pair.common lab).order (scalar x) = (pair.common lab).ξ x
  bDegree : ∀ x, (pair.common lab).depth ((pair.common lab).order x) = pair.axes.ord.arc (shared x)
  bDepth : ∀ x, (pair.common lab).S ((pair.common lab).order x) = pair.axes.dep.arc κ power (shared x)
  bSlot : ∀ x, (pair.common lab).slot ((pair.common lab).order x) = pair.axes.layout.arc (shared x)
  bWind : ∀ x, (pair.common lab).wind ((pair.common lab).order x) = pair.axes.wind (shared x)
  bPhase : ∀ x, (pair.common lab).shift ((pair.common lab).order x) = pair.axes.shift (shared x)
  aAxis : ∀ h, ((pair.list lab).b h).axis = (pair.list lab).ax
  bAxis : ∀ h, ((pair.common lab).b h).axis = (pair.common lab).ax
  aOrder : ∀ h, (pair.list lab).depth = ((pair.list lab).b h).e
  bOrder : ∀ h, (pair.common lab).depth = ((pair.common lab).b h).e
  aRoutes : ∀ h, ↑((pair.list lab).p h).moving.routeTest ⊆ Set.range (pair.list lab).φ
  bRoutes : ∀ h, ↑((pair.common lab).p h).moving.routeTest ⊆ Set.range (pair.common lab).φ
  aInputs : ∀ h y, (((pair.list lab).p h).moving.r y).InputsOver (pair.list lab).φ
  bInputs : ∀ h y, (((pair.common lab).p h).moving.r y).InputsOver (pair.common lab).φ
  aCover : ↑pair.scalar.o.2.1 ⊆ Set.range (pair.list lab).φ
  bCover : ↑pair.scalar.o.2.1 ⊆ Set.range (pair.common lab).φ
  aMesh : (pair.list lab).depth ∘ (pair.list lab).ξ = CompositeHeights.mesh pair.scalar.P.e
  bMesh : (pair.common lab).depth ∘ (pair.common lab).ξ = CompositeHeights.mesh pair.scalar.P.e
  arcMesh : (pair.list lab).depth ∘ (pair.list lab).ξ = pair.scalar.ℓ.e
  arcPitch : (pair.list lab).S ∘ (pair.list lab).ξ = pair.scalar.ℓ.S

/-- Coordinate orders of the two original charts at one label. -/
abbrev Roles (lab : P.Label) : Prop := PairRoles pr.pair alt.1.exponent lab

/-- Keep the arithmetic fields, marked axes and placement of both original lists. -/
def Positions : Prop := ∀ lab, pr.Roles lab

set_option maxHeartbeats 400000 in
/-- The H word of the actual menu fits before replication. The
zero delay witnesses the common capacity at the chosen spread. -/
theorem letters_from_book {w₀ : Charges q j} {G₁ : ℕ → ℝ}
    (paid : w₀.OnPacket (ins.books j) G₁ pl) (i : ℕ) (hi : pl.plan.threshold ≤ i)
    (P : Packet a.r q.E q.D z.B (OrdinaryLevels.refineOpens q.Xp q.Hl (q.U₀ j)).W
      q.t i (q.w j).w.q)
    {L₁ : Type} [CommRing L₁] [IsDomain L₁] (lifts : ℕ+)
    (spread : SpreadFrames L₁ (2 * f.π.a) a.d pl.plan.Active)
    (pick : Request (2 * f.π.a) a.d → pl.plan.Active → Choices st.formats tf)
    (sel : ∀ ν y, spread.five ν y = (ins.books j).templates (ν, pick ν y))
    (ν : Request (2 * f.π.a) a.d) (y : pl.plan.Active) :
    let entry := (ins.books j).entry ν (pick ν y) .H
    ((entry.plan.design entry.pick).pair.letters : ℝ) + 2 ≤ pl.plan.env.F := by
  intro entry
  obtain ⟨_, _, days⟩ := paid i hi P L₁ lifts spread pick sel
  obtain ⟨d, _, _, _, _, _, packet⟩ := days 0
  have design := (packet ν y .H).1
  rw [show entry.plan.design entry.pick = _ from design]
  exact (add_le_add_left (Nat.cast_le.mpr
    ((d.spread.generic.table lifts).prescription.letters_le ν y .H)) 2).trans d.letters

omit [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] [NumberField f.π.F] in
/-- Pay the moving term of either H list with the reserved rate.
The price of the stage is fixed by `ModelCert.listed`. Take the
letter bound from `DirectCommon.letters` and `Prescriptions.letters_le`.
Only the word and the issued pile size need to be identified. -/
theorem row_from_book {letters jets length : ℕ} {F₀ : ℝ}
    (t : st.formats.Z) (H pile : ℝ)
    (same : pile = DiagramBounds.size (cert.quote.reservation.bill t).invoice.recipe.pile)
    (hF : (letters : ℝ) + 2 ≤ F₀)
    (control : ins.Emax j =
      cert.traceControl (fun _ => H) (fun _ => jets) (fun _ => length) j) :
    ∃ (m : ℕ) (rate : ℝ),
      letters ≤ m ∧ (m : ℝ) + 2 ≤ F₀ ∧
      pile * movingRate H v.regime.C (jets + 1) length + F₀ ≤ rate ∧
      rowControl F₀ (rowRate m rate) ≤ ins.Emax j F₀ := by
  subst pile
  have bounds := (trace_format (cert.movingCharge (fun _ => H)
    (fun _ => jets) (fun _ => length) j)).choose_spec F₀ letters hF
  obtain ⟨m, rate, word, bound, charge, paid⟩ := bounds
  exact ⟨m, rate, word, bound, charge t, (paid.symm.trans (congrFun control.symm F₀)).le⟩

set_option cleanup.letToHave false in
set_option maxHeartbeats 400000 in
/-- Bounds for one physical pair, with the letter count, common rates
and the chosen word capacity supplied by the menu. -/
def pairLimits {labels : Type} {marks marksB : labels → ℕ}
    {Δ : Type} [Fintype Δ] {o₁ d r₀ : ℕ} {exponent charge κ : ℝ}
    {level : ℕ} {frames : ∀ t, MarkedCharts.SeedFrames (Ls.line t).cage.W}
    (pair : PhysicalPair labels marks marksB Δ o₁ d r₀ exponent charge κ level Ls frames)
    (length jets letters order : ℕ) (amp C cap H room ceiling : ℝ) : Prop :=
  let v₀ := pair.moving
  let s₀ := pair.scalar
  let a₀ := pair.axes
  (∀ t, (pair.sources t).l ≤ length ∧ (pair.sources t).jets ≤ jets) ∧
  Ready κ v₀.m v₀.p ∧
  pair.η = amp ∧
  a₀.ord.em.val = order ∧
  a₀.dep.Sm.val = C * κ ∧
  a₀.dep.delta.val = cap ∧ a₀.dep.error.val = cap ∧
  (∀ τ : qbar →+* ℂ, s₀.P.w.s (Emb.ofCompleted none τ) ≤ a₀.dep.Ss.val) ∧
  (∃ family : ∀ z, SeedEstimates.CuspPath.Family s₀.P s₀.o s₀.d
        (SeedEstimates.band s₀.ι s₀.p z),
      s₀.mesh = SeedEstimates.tateMesh family ∧ ↑s₀.o.2.1 ⊆ Set.range s₀.φ) ∧
  ∃ (m : ℕ) (rate : ℝ),
    letters ≤ m ∧
    (m : ℝ) + 2 ≤ room ∧
    DiagramBounds.size v₀.budget.invoice.recipe.pile *
      movingRate H C (jets + 1) length + room ≤ rate ∧
    rowControl room (rowRate m rate) ≤ ceiling

set_option cleanup.letToHave false in
set_option maxHeartbeats 400000 in
/-- Bounds for both lists, before replication.

* Use the two bills at the H entry of `ins.books j` for the menu
  equalities. The displayed seed sources have the menu's walk and
  jet bounds. `SourceRecipe.issue` gives the moving plan and `Ready`.
* Take the dyadic amplitude of the alternative, the full ledger's
  order at `ins.top i`, and `Depths.atPitch` at the reserved cusp and
  `ins.C` for the error and perturbation. These choices are made on
  the stage axes.
* Use the pool from `BothLists.book` and its `PaidPool` bound at all
  embeddings. Intersect the stage tail with the bound of its fixed
  joint constant by the cusp pitch. `ScalarBills.issue` on the chosen
  paths gives the mesh. Include the scalar extras in the chosen field.
* Specialize `OnPacket` to the seed spread with zero delay for the
  letter bound. Apply `row_from_book` to the moving bill at this very
  entry. `ModelCert.listed` fixes the cost function of the format used
  in `ins.Prepared`. All four bounds use this same envelope. -/
def Limits (length jets : ℕ) : Prop :=
  let v₀ := (rowPair).moving
  let s₀ := (rowPair).scalar
  let entry := (ins.books j).entry rq (ins.pick j pl.plan i hi P rq alt) .H
  let room := pl.plan.env.F
  v₀.prep.meal.menu = (cert.bills.input entry.index).moving ∧
  s₀.prep.meal.menu = (cert.bills.input entry.index).scalar ∧
  pairLimits (rowPair) length jets (entry.plan.design entry.pick).pair.letters
    (order₁).val (Flags.Amplitude.dyadic alt.1.val.val.2.2) v.regime.C ins.C
    m₀.seed_discs.choose room (ins.Emax j room)

set_option cleanup.letToHave false in
set_option maxHeartbeats 400000 in
/-- The original table, source lines and cost hypotheses of the pair
to be replayed. The geometric premise for the invoice applies to this
same pair and the same bounds on jets and length. -/
def Inputs (geometry : ℕ → ℕ → Prop) : Prop :=
  ∃ late : refs.start j ≤ i, ∃ ready : m₀.site.Ready q j i,
    pr.SourceRows (refs.reference j i late ready).fixedInstruction.rule ∧
    (∀ l h, ((rowPair).list l |>.ticket h).Original) ∧
    (∀ l h, ((rowPair).common l |>.ticket h).Original) ∧
    (∀ l h (t : (rowPair).B × Fin (rowPair).moving.N),
      ((rowPair).list l |>.ticket h).line t.1 = ((rowPair).sources t).i) ∧
    (∀ l h (t : (rowPair).B × Fin (rowPair).moving.N),
      ((rowPair).common l |>.ticket h).line t.1 = ((rowPair).sources t).i) ∧
    (∀ t, ((rowPair).sources t).g (((rowPair).sources t).pr 0) = 1) ∧
    pr.Positions ∧ ∃ length jets, pr.Limits length jets ∧ geometry length jets

end IssuePair
end HReading
end Coverage
end
end SectionConjecture.LogBound.TorusSelection
