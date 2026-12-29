import SectionConjecture.LogBound.TorusSelection.PacketLifts

/-!
# Issued rows in the two H banks

Read the prescribed arc and common lifts at each original ordinal with
one registered instruction before any event pairing is selected.
-/
set_option autoImplicit false

namespace SectionConjecture.LogBound

noncomputable section

open Filter OAI.Analysis.Harmonic OAI.NumberTheory.Transcendence
open PeriodBounds VolumeComparison Puiseux Groups
open Schanuel Presentation Circuit CAT Window
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost Construction JointPlan Flags
open HodgeBounds.DiagramBounds ProductDisks BoundaryCosts HodgeBounds
open FinitePanels Schanuel.Pairing FullRows LeafLinks LeafPlacement LeafTemplates
open BoundaryCosts.Physical LeafGates ArchOutput
open scoped Alphabet Classical OAI.Analysis.Harmonic

attribute [local instance] beltPositionSky

attribute [local instance] WindowErrors.Arch.nonzero

namespace SeedEstimates.ArchSlice

open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open ShearCalibration AnnularComparison
open Schanuel.ThermalPrice PriceChange PriceBounds
open scoped Grid

attribute [local instance] mask_full Sampling.full

open OperandSheets CostedLists PriceRows MarkedCatalogue
open OperandLetters PlacementMean RowLaws InternalSheets TraceCharts Topology
open MovingGates SignedSamples Pivot TraceRows

variable {B : Type} [Fintype B] {ι : B → Type} [∀ z, Finite (ι z)]
    {k J α η' : ℝ} (v : Moving ι k J α) (η : ℝ) (s : Program k η' J α)
    (n : ℕ) (M : Reg ℕ) (P : ℕ) [NeZero P] (d : ℕ → ℕ) [∀ i, NeZero (d i)]
    {R : Type} {m m' : Menu} (hm : v.prep.meal.menu = m) (hm' : s.prep.meal.menu = m')
    {t C₁ ζ : ℝ} {r : R → List ℝ} (fit : Fits (Sum.elim (pairSites k m m') r) t)
    (F : SignalTerms.Tree R) (q : ℕ) (hc : 0 < C₁) (K : ℝ) (hz : 0 < ζ)
    (D : DigitLayout (v.page η n) M (scalarPage s n) (pairSites k m m') r)
    (hw : ((v.page η n).prod (M.prod (scalarPage s n))).Dyadic)
    (i : ℕ)

variable {v η s n M P d hm hm' fit F q hc K hz D hw i}
    {c₀ : RowLaws.Parameters} {hk : 2 ≤ k} {j N : ℕ} {cap δ : ℝ} {env : Envelope}
    {Δ : Type}

namespace BeltRows

variable (a : BeltRows v η s n M P d hm hm' fit F q hc K hz D hw i c₀ N hk j cap δ env)
    {r₀ : ℕ} {α₀ charge : ℝ}
    (b : RoleSlots.BeltAxes Δ c₀.ordinary c₀.privateDim r₀ α₀ charge)
    (σ : ℝ) {I : Type} (leg : I ↪ RoleSlots.Arc Δ) (both : RoleSlots.Common Δ ↪ I)

namespace Position

open RoleSlots

variable {a b σ}

/-- The embedding on the common list from the shared role view. -/
def insidePort (p : a.Position b σ shared (Function.Embedding.refl _)) :
    Bool ⊕ Δ ↪ a.Y :=
  wire.trans p.view.port

end Position
end BeltRows
end SeedEstimates.ArchSlice
end
end SectionConjecture.LogBound

namespace SectionConjecture.LogBound.TraceCharts
noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open Filter Topology Metric Polynomial InternalSheets MovingGates
open Real (exp)

open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors LegendreBlock
open SampleDisc VolumeComparison Puiseux
open scoped TensorProduct Classical

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {σ : k →+* ℂ} {O : OriginChart G}
  {s : V.family.Normalized O} {ι : Type} {z : ι → O.R}

open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily Transport
open Arith LocalSplitting FullRows Specialize EndpointBase

namespace SeedLines

variable {S : Type} {J I H : S → Type} {D : ∀ t, B.Paths (J t) (I t) (H t)}
  {C : (Centre.Paths.jointPaths D).OnCover s z σ} (a : SeedLines C)
  (F : ∀ t, SeedFrames (a.line t).cage.W)
  [Fintype S] (levels : S → ℕ)
  (e₀ : ℕ+) (he₀ : ∀ i, Nat.card (GL (F i).I (ZMod (2 ^ levels i))) ∣ e₀.val)

variable [DecidableEq S] [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]

variable {Λ : Type} [Fintype Λ] {b₀ : ℕ}
  (u : AtOrder.joint a F levels e₀ he₀ →+* qbar)
  (h₀ : 1 ≤ b₀)

open Receiver
open SeedEstimates.ArchSlice (Wire)
open HodgeBounds.FourierGates (PrescribedBranch)
open HodgeBounds.CompositeHeights (Airy)

variable {k₁ A₁ X₁ I₁ : Type} [CommRing k₁] [CommRing A₁] [Algebra (MvPolynomial X₁ k₁) A₁]
  [Fintype I₁] {p₁ : A₁ →+* qbar}
  {η : X₁ → Option I₁} (L₁ : Receiver.Lift k₁ p₁ η) (π : C.P.Cover B.ring →+* A₁)
  {J₁ : Type} [Fintype J₁] [DecidableEq J₁] {E₁ : IntermediateField ℚ qbar} {d₁ : Axes J₁}
  (u₁ : Axes.Inputs d₁ E₁ I₁)

open SeedEstimates.ArchSlice (HRead Moving issuedWire_onAxes)
open Schanuel Presentation Circuit HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Construction BoundaryCosts Schanuel.ThermalPrice LeafGates
open scoped Grid Alphabet

variable {a F levels e₀ he₀ u h₀ L₁ π u₁}
    {ℓ : PrescribedBranch ℂ} {e₁ : J₁ → ℕ+}
variable {B₀ : Type} [Fintype B₀] {ι₀ : B₀ → Type} [∀ j, Finite (ι₀ j)]
    {κ J₀ ε : ℝ} (v : Moving ι₀ κ J₀ ε)
    (f : ∀ j, a.BeltSource F levels b₀ (SeedEstimates.band ι₀ v.p j))

attribute [local instance] beltGateSky

variable [DecidableEq Λ] (δ : a.TicketShift F levels e₀ he₀)

/-- Read the original tickets in the prescribed order. Each ordinal
selects a sheet and the lift at its own centre. -/
def readInOrder {A : Type} {count : ℕ} (ordinal : A ≃ Fin count)
    (ticket : Fin count → AtOrder.joint a F levels e₀ he₀ →+* qbar)
    (level : 1 ≤ b₀) (point : Fin count → A₁ →+* qbar)
    (lift : ∀ i, Receiver.Lift k₁ (point i) η) (incl : C.P.Cover B.ring →+* A₁)
    (input : Axes.Inputs d₁ E₁ I₁) (port : J₁ ↪ Λ)
    (p : A → HRead v) (chart : ∀ h, (p h).moving.Chart Λ)
    (depth : Λ → ℕ+) (W : Λ → ℝ) (ax : Bool ↪ Λ)
    (br : PrescribedBranch ℂ) (ρ : qbar →+* ℂ) (θ : Λ → Circle) : Prop :=
  ∀ h, OrderedReading v f δ (ticket (ordinal h)) level (lift (ordinal h)) incl input port
    ⟨p h, chart h⟩ depth W ax br ρ θ

end SeedLines
end
end SectionConjecture.LogBound.TraceCharts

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

open Schanuel Presentation
open OAI.Analysis.Harmonic
open scoped Alphabet Grid
attribute [local instance] beltGateSky

section

variable (order : InOrder m₀ ins ξc Ce pts b₁)
    (rule : Ls.TicketInstruction F.frames (fun _ => ins.top i)
      ((Ls.family F.frames).orderUpTo (ins.top i))
      (Ls.dvd_orderUpTo F.frames (fun _ => ins.top i) (top := ins.top i) (fun _ => le_rfl)))
    (src : ∀ j, Ls.BeltSource F.frames (fun _ => ins.top i) 1
      (SeedEstimates.band b₁.ι₁ b₁.v.p j))

set_option cleanup.letToHave false in
set_option maxHeartbeats 400000 in
/-- The lead reading before the choice of any event pairing. -/
def orderedLead (l : P.Label) (br : PrescribedBranch ℂ)
    (ρ : qbar →+* ℂ) (θ : (b₁.lead l).Y → Circle) : Prop :=
  let _ := coverAlgebra m₀.site.patch (r.P.Cover Bᵣ.ring) (m₀.site.right.r ∘ m₀.site.right.coord)
  let incl := fromCover m₀.site.patch.plus.toRingHom (r.P.Cover Bᵣ.ring)
  let A := b₁.lead l
  ∀ h : A.A,
    let pos := order.arc l h
    OrderedReading (κ := (a.r.round.k i : ℝ)) (J₀ := b₁.J₀) (ε := b₁.α₀)
      (a := Ls) (F := F.frames) (b₀ := 1)
      (levels := fun _ => ins.top i) (e₀ := (Ls.family F.frames).orderUpTo (ins.top i))
      (he₀ := Ls.dvd_orderUpTo F.frames (fun _ => ins.top i) (top := ins.top i)
        (fun _ => le_rfl)) (B₀ := b₁.B₀) (ι₀ := b₁.ι₁)
      (Λ := A.Y) (k₁ := k)
      (A₁ := Pullback.Cover m₀.site.patch.plus.toRingHom (r.P.Cover Bᵣ.ring))
      (X₁ := m₀.site.S.b.J ⊕ m₀.site.S.b.J)
      (I₁ := m₀.site.S.b.J ⊕ m₀.site.S.b.J) (η := some)
      (J₁ := Option (Division.Slots e.Y e.Y f.π.a) ⊕ Bool ⊕ Division.Slots e.Y e.Y f.π.a)
      (d₁ := wireAxes.right (Option (Division.Slots e.Y e.Y f.π.a)))
      b₁.v src rule.shift
      (sheetLeft (pl := pl) (hi := hi) (rq := rq) (alt := alt) m₀ ins ξc Ce pts l pos) le_rfl
      (liftLeft (pl := pl) (hi := hi) (rq := rq) (alt := alt) m₀ ins ξc Ce pts l pos)
      incl (packetArcInputs m₀ ins Ce pts b₁)
      (b₁.arc l).leadPort ⟨A.p h, A.b h⟩ A.depth A.S A.ax br ρ θ

set_option cleanup.letToHave false in
set_option maxHeartbeats 400000 in
/-- The inside reading before the choice of any event pairing. -/
def orderedInside (l : P.Label) (br : PrescribedBranch ℂ)
    (ρ : qbar →+* ℂ) (θ : (b₁.inside l).Y → Circle) : Prop :=
  let _ := coverAlgebra m₀.site.patch (r.P.Cover Bᵣ.ring) (m₀.site.right.r ∘ m₀.site.right.coord)
  let A := b₁.inside l
  readInOrder (κ := (a.r.round.k i : ℝ)) (J₀ := b₁.J₀) (ε := b₁.α₀)
      (a := Ls) (F := F.frames) (b₀ := 1)
      (levels := fun _ => ins.top i) (e₀ := (Ls.family F.frames).orderUpTo (ins.top i))
      (he₀ := Ls.dvd_orderUpTo F.frames (fun _ => ins.top i) (top := ins.top i)
        (fun _ => le_rfl)) (B₀ := b₁.B₀) (ι₀ := b₁.ι₁)
      (Λ := A.Y) (k₁ := k)
      (A₁ := Pullback.Cover m₀.site.patch.plus.toRingHom (r.P.Cover Bᵣ.ring))
      (X₁ := m₀.site.S.b.J ⊕ m₀.site.S.b.J)
      (I₁ := m₀.site.S.b.J) (η := freeze (X := m₀.site.S.b.J) (I := m₀.site.S.b.J))
      (J₁ := Bool ⊕ Division.Slots e.Y e.Y f.π.a) (d₁ := wireAxes)
      (E₁ := ⊤) (A := A.A)
      (count := (marksRight (pl := pl) (hi := hi) (rq := rq) (alt := alt) m₀ ins ξc Ce pts l).marks)
      b₁.v src rule.shift (order.common l)
      (sheetRight (pl := pl) (hi := hi) (rq := rq) (alt := alt) m₀ ins ξc Ce pts l) le_rfl
      (centreRight (pl := pl) (hi := hi) (rq := rq) (alt := alt) m₀ ins ξc Ce pts l)
      (liftRight (pl := pl) (hi := hi) (rq := rq) (alt := alt) m₀ ins ξc Ce pts l)
      (fromCover m₀.site.patch.plus.toRingHom (r.P.Cover Bᵣ.ring))
      (packetCommonInputs m₀ ins b₁) (b₁.common l).insidePort
      A.p A.b A.depth A.S A.ax br ρ θ

/-- Both ordered readings at the prescribed branches for every label. -/
def Rows : Prop :=
  ∀ l,
    let A := b₁.lead l
    let B := b₁.inside l
    ∃ (σA σB : qbar →+* ℂ) (θA : A.Y → Circle) (θB : B.Y → Circle)
      (brA brB : PrescribedBranch ℂ),
      b₁.axes.ord.em = brA.d ∧ b₁.axes.ord.em = brB.d ∧
      orderedLead m₀ ins ξc Ce pts b₁ order rule src l brA σA θA ∧
      orderedInside m₀ ins ξc Ce pts b₁ order rule src l brB σB θB

end

/-- Choose the registered reference once at every sufficiently late stage.
The lower bound on the stage permits the levels required by all the
arrows. It precedes the choice of packet, positions and event pairings. -/
structure References where
  start : ℕ → ℕ
  reference : ∀ j i, start j ≤ i → m₀.site.Ready q j i → Ls.RegisteredFrames F.frames
    (fun _ => ins.top i) ((Ls.family F.frames).orderUpTo (ins.top i))
    (Ls.dvd_orderUpTo F.frames (fun _ => ins.top i) (top := ins.top i) (fun _ => le_rfl))

variable (refs : References m₀ ins)

/-- A pair of issued lists with specified registration and sources.
The two original-chart tests and the line tests use the same register.
The reading test uses the stored order and these very sources. -/
structure ListReceipt (Late Ready Height Window : Prop) (Order : Type*) (Register : Type*)
    (Source : Type*)
    (first second : Register → Prop) (left right : Register → Source → Prop)
    (central : Source → Prop) (read : Late → Ready → Order → Source → Prop) where
  late : PLift Late
  ready : PLift Ready
  height : PLift Height
  window : PLift Window
  order : Order
  registered : Register
  originalArc : PLift (first registered)
  originalCommon : PLift (second registered)
  sources : Source
  lineArc : PLift (left registered sources)
  lineCommon : PLift (right registered sources)
  start : PLift (central sources)
  rows : PLift (read late.down ready.down order sources)

set_option maxHeartbeats 400000 in
/-- The original two lists, with their preassigned common instruction.
Keep both full table comparisons for the hot opening. The source line
of each occupied bin is fixed at all its occurrences. -/
abbrev Receipt :=
  ListReceipt (refs.start j ≤ i) (m₀.site.Ready q j i) (b₁.m₀ = j₀ + 3)
    (b₁.w₀ = (((pl.calendar i hi alt.1).raw j₀).window n : ℕ))
    (InOrder m₀ ins ξc Ce pts b₁)
    (b₁.Registered F.frames (fun _ => ins.top i))
    (∀ j, Ls.BeltSource F.frames (fun _ => ins.top i) 1 (SeedEstimates.band b₁.ι₁ b₁.v.p j))
    (fun reg => ∀ l m, (reg.arc l m).Original)
    (fun reg => ∀ l m, (reg.common l m).Original)
    (fun reg src => ∀ l m (t : b₁.B₀ × Fin b₁.v.N), (reg.arc l m).line t.1 = (src t).i)
    (fun reg src => ∀ l m (t : b₁.B₀ × Fin b₁.v.N), (reg.common l m).line t.1 = (src t).i)
    (fun src => ∀ j, (src j).g ((src j).pr 0) = 1)
    (fun late ready order src => Rows m₀ ins ξc Ce pts b₁ order
      (refs.reference j i late ready).fixedInstruction.rule src)

set_option maxHeartbeats 400000 in
/-- The record of a day is at the centres of this packet. It gives back
the actual rows and charts before fitting and compiling the programs. -/
def record : DayRecord m₀ ins :=
  fun _ pl _ hi P Ce pts {T η n j₀ ν alt} day =>
    ∃ b : IssuedBelts pl hi P T η (Division.Slots e.Y e.Y f.π.a) ins.r₀
        (TorusLevels.ruleCharge m₀.site.Q).value n j₀ ν alt,
      b.day = day ∧ Nonempty (Receipt m₀ ins ξc Ce pts b refs)

end HReading
end Coverage
end
end SectionConjecture.LogBound.TorusSelection
