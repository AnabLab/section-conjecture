import SectionConjecture.LogBound.TorusSelection.SiteReceivers
import SectionConjecture.LogBound.TorusSelection.RegisteredDesign
import SectionConjecture.LogBound.TorusSelection.PreparedCosts
import SectionConjecture.LogBound.TorusLevels.IssuedReceiver
import SectionConjecture.LogBound.TorusSelection.ModelSite
import SectionConjecture.LogBound.TorusSelection.PriceCert
import SectionConjecture.LogBound.TorusSelection.BudgetRoom

/-!
# The registered design from the local seed site

Part of #2920 (`make` in the assembly over `K₀.withDesigns ok`). The seed data of a
`RegisteredDesign` are those of one `SeedSite` at the local site. At every packet the site
gives the conjugation, the reference points and the seed events (`SeedSite.receivers`), and
the common choices of the packet are taken on the spread of the seed lines.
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

set_option quotPrecheck false in
local notation "C₁" => (SeedFrames.bottomProduct F.frames 1).val

/-- The reading data of one packet that the site does not fix: a lift pairing at each
label with both identifications of its fibre. The pairing is read after `hdv`; any
proof of it gives the same data. -/
def PacketPairing {i : ℕ} {E : IntermediateField f.π.F ℂ_[p]} {Dg : z.s.Ring c}
    {B₀ : Disk l.T ℂ_[p]} {W : Set (Dg.S → ℂ_[p])} {t : ℕ} {wq : ℕ}
    (P : Packet a.r E Dg B₀ W t i wq) {Hl : Dg.ListOnOpen (fun y : e.Y => y.val) e.A.rate
      e.A.field e.A.exponent} (Ce : ∀ l : P.Label, MarkedCentres.Centre P l Hl)
    (hdv : ∀ l, IsUnit ((Ce l).g.q (a.r.level i) r.P.d)) : Type :=
  Σ' (Z : ∀ _ : P.Label,
      JointPlan.Centres.LiftPairing (S := Localization.Away r.P.d) (r.P.Cover Bᵣ.ring) k)
    (iz : P.Label → ℕ)
    (_ : ∀ l, (Z l).Γ (iz l) ≃ Sol r.P.zeroPoint (r.P.Cover Bᵣ.ring)),
    ∀ l, (Z l).Γ (iz l) ≃ Sol
      (AlgHom.toRingHom (Fractions.lift r.P.d ((Ce l).g.q (a.r.level i)) (hdv l)))
      (r.P.Cover Bᵣ.ring)

/-- The conclusion of the site at one stage: the conjugation, the reference points and the
seed events at every packet over the `j`-th open and every family of centres. -/
def SeedSite.Ready (s : SeedSite r C Ls F Menus C₁ z) (q : WorkingAt z) (j i : ℕ) : Prop :=
  ∀ (P : Packet a.r q.E q.D z.B (OrdinaryLevels.refineOpens q.Xp q.Hl (q.U₀ j)).W
      q.t i (q.w j).w.q) (Ce : ∀ l : P.Label, MarkedCentres.Centre P l q.Hl),
    ∃ g : qbar ≃ₐ[ℚ] qbar, (∀ l x, g (s.Q.ground.φ x) = (Ce l).ext.toQ x.val) ∧
    (∀ l, ∃ hdv : IsUnit ((Ce l).g.q (a.r.level i) r.P.d),
      CommonPointsAt s.patch ((Ce l).g.q (a.r.level i))
        (g.symm.toRingEquiv.toRingHom.comp (Ce l).ext.toQ) hdv) ∧
    ∀ l (μ : Fin (2 * f.π.a) → ℤ) (w : qbar →+* ℂ_[p]),
      w.comp (subq P.point.C.sample.s.L) ∈ P.readings.event l μ →
      SeedEvent Ls s.patch s.right s.Y a.r P Ce g l μ w s.R₀' s.ε s.δ'
        F.frames (fun _ => 1) (fun _ => le_rfl) C₁

set_option linter.unusedSectionVars false in
/-- The points of a seed receipt at a ready stage, from the pairing of the packet. The
auxiliary chart centre of every seed is that of one lift `u₀` of the origin under one
coefficient embedding `χ₀` (trmark 190–218, 269–282; `SeedRooms.seedMarked_atLift`). -/
private theorem SeedSite.seedPoints (s : SeedSite r C Ls F Menus C₁ z) {q : WorkingAt z} {j i : ℕ}
    (χ₀ : k →+* qbar) (u₀ : Sol r.P.zeroPoint (r.P.Cover Bᵣ.ring))
    (h : s.Ready q j i) (P : Packet a.r q.E q.D z.B
      (OrdinaryLevels.refineOpens q.Xp q.Hl (q.U₀ j)).W q.t i (q.w j).w.q)
    (Ce : ∀ l : P.Label, MarkedCentres.Centre P l q.Hl)
    (pair : ∀ hdv : ∀ l, IsUnit ((Ce l).g.q (a.r.level i) r.P.d),
      Nonempty (PacketPairing P Ce hdv)) :
    Nonempty (SeedPoints Ls s.patch s.right s.Y a.r P Ce s.R₀' s.ε s.δ' F.frames
      (fun _ => 1) (fun _ => le_rfl) C₁) := by
  obtain ⟨g, hg, hpts, hev⟩ := h P Ce
  choose hdv href using hpts
  obtain ⟨Z, iz, bA, bB⟩ := Classical.choice (pair hdv)
  exact ⟨⟨g, hg, hdv, href, hev, Z, iz, bA, bB,
    fun _ t => (χ₀.comp u₀.toRingHom).comp (Ls.coverBase t)⟩⟩

open SeedEstimates PricePlan OperandLetters PriceChange TourFormats.ScalarBills
open CatalogueLevels.PhysicalLayer JointPlan.Centres MarkedDraws CostedLists

attribute [local instance] ListTerms.finite ListTerms.tails PacketRates.finite

variable {q : WorkingAt z} {v : BudgetAt z} {st : SourceTerms} {tf : ScalarFormats}
  {rq : Quoted z st v} {bills : TourFormats.ScalarBills rq.reservation tf}


/-- The spread of the seed lines at the given marking levels, with the common order of all
levels up to `top` (trmark 189–219) and the booked five entries. -/
abbrev seedSpreadFrames (F : Ls.Frames Λ) {j : ℕ}
    (b : PreparedPlan a.r q.E z.B q.t (q.w j) v.regime) {T : ℝ}
    (m₀ : Booked bills T)
    (pick : Request (2 * f.π.a) a.d → b.plan.Active → Choices st.formats tf)
    (levels : Request (2 * f.π.a) a.d → b.plan.Active → ϑ → ℕ) (top : ℕ)
    (hl : ∀ ν y t, levels ν y t ≤ top) (ξc : r.P.Cover Bᵣ.ring →+* ℂ) :
    SpreadFrames (SpreadSheets.Base (r.P.fromSpread Bᵣ.ring)) (2 * f.π.a) a.d b.plan.Active :=
  (SeedLines.AtOrder.issueFactors Ls (fun _ _ => F.frames) levels
    (fun _ _ => (Ls.family F.frames).orderUpTo top)
    (fun ν y t => Ls.dvd_orderUpTo F.frames (levels ν y) (hl ν y) t)
    (fun ν y => m₀.templates (ν, pick ν y))).family.spread ξc

/-- The common choices that `Charges.OnPacket` issues at a packet, for a spread, a cost and
a delay: the body of `OnPacket` after its choice of `d`. -/
def IssuedAt {j : ℕ} (w₀ : Charges q j) {T : ℝ} (m₀ : Booked bills T) (G₁ : ℕ → ℝ)
    (b₀ : PreparedPlan a.r q.E z.B q.t (q.w j) v.regime) {i : ℕ} (hi : b₀.plan.threshold ≤ i)
    (P : Packet a.r q.E q.D z.B (OrdinaryLevels.refineOpens q.Xp q.Hl (q.U₀ j)).W
      q.t i (q.w j).w.q) {U₁ : Type} [CommRing U₁] [IsDomain U₁] {lifts : ℕ+}
    (spread : SpreadFrames U₁ (2 * f.π.a) a.d b₀.plan.Active)
    (pick : Request (2 * f.π.a) a.d → b₀.plan.Active → Choices st.formats tf)
    (cost : Placements.Prices b₀.plan i v.regime
      (spread.generic.table lifts).prescription.limit)
    (delay : ℕ → ℕ) (d : b₀.DirectCommon U₁ lifts i hi P a.d) : Prop :=
  d.spread = spread ∧ d.delay = delay ∧ d.η = z.δ / 100 ∧ d.cost ≍ cost ∧
    d.cost.growth = G₁ i ∧
    ∀ ν y j₀, let e₀ := m₀.entry ν (pick ν y) j₀
      e₀.plan.design e₀.pick = (d.spread.five ν y).reading j₀ ∧
      e₀.plan.T ≤ b₀.plan.env.F ∧
      8 * (((1 + 2 ^ e₀.plan.q) * (m₀.E + m₀.E) : ℕ) + 1 : ℝ) + 2 ≤ b₀.plan.env.F ∧
      10 * gateAllowance (bills.input e₀.index).moving +
        5 * gateAllowance (bills.input e₀.index).scalar + w₀.terminal ≤ b₀.plan.env.F

set_option linter.unusedSectionVars false in
/-- `Charges.OnPacket`, read through `IssuedAt`. -/
private theorem Charges.OnPacket.issued {j : ℕ} {w₀ : Charges q j} {T : ℝ} {m₀ : Booked bills T}
    {G₁ : ℕ → ℝ} {b₀ : PreparedPlan a.r q.E z.B q.t (q.w j) v.regime}
    (h : w₀.OnPacket m₀ G₁ b₀) {i : ℕ} (hi : b₀.plan.threshold ≤ i)
    (P : Packet a.r q.E q.D z.B (OrdinaryLevels.refineOpens q.Xp q.Hl (q.U₀ j)).W
      q.t i (q.w j).w.q) (U₁ : Type) [CommRing U₁] [IsDomain U₁] (lifts : ℕ+)
    (spread : SpreadFrames U₁ (2 * f.π.a) a.d b₀.plan.Active)
    (pick : Request (2 * f.π.a) a.d → b₀.plan.Active → Choices st.formats tf)
    (sel : ∀ ν y, spread.five ν y = m₀.templates (ν, pick ν y)) :
    ∃ cost : Placements.Prices b₀.plan i v.regime
        (spread.generic.table lifts).prescription.limit,
      cost.growth = G₁ i ∧ ∀ delay : ℕ → ℕ, ∃ d : b₀.DirectCommon U₁ lifts i hi P a.d,
        IssuedAt w₀ m₀ G₁ b₀ hi P spread pick cost delay d :=
  h i hi P U₁ lifts spread pick sel

/-- The common choices issued on the seed spread, at the picked choices and levels. -/
abbrev SeedIssued (F : Ls.Frames Λ) {j : ℕ} (w₀ : Charges q j) {T : ℝ} (m₀ : Booked bills T)
    (G₁ : ℕ → ℝ)
    (b₀ : PreparedPlan a.r q.E z.B q.t (q.w j) v.regime) {i : ℕ} (hi : b₀.plan.threshold ≤ i)
    (P : Packet a.r q.E q.D z.B (OrdinaryLevels.refineOpens q.Xp q.Hl (q.U₀ j)).W
      q.t i (q.w j).w.q)
    (pick : Request (2 * f.π.a) a.d → b₀.plan.Active → Choices st.formats tf)
    (levels : Request (2 * f.π.a) a.d → b₀.plan.Active → ϑ → ℕ) (top : ℕ)
    (hl : ∀ ν y t, levels ν y t ≤ top) (ξc : r.P.Cover Bᵣ.ring →+* ℂ) {lifts : ℕ+}
    (cost : Placements.Prices b₀.plan i v.regime
      ((seedSpreadFrames F b₀ m₀ pick levels top hl ξc).generic.table lifts).prescription.limit)
    (delay : ℕ → ℕ)
    (d : b₀.DirectCommon (SpreadSheets.Base (r.P.fromSpread Bᵣ.ring)) lifts i hi P a.d) :
    Prop :=
  IssuedAt w₀ m₀ G₁ b₀ hi P (seedSpreadFrames F b₀ m₀ pick levels top hl ξc) pick cost delay d


set_option linter.unusedSectionVars false in
/-- The five entries of the seed spread are the booked ones at the picked choices. -/
private theorem seedSpreadFrames_five (F : Ls.Frames Λ) {j : ℕ}
    (b : PreparedPlan a.r q.E z.B q.t (q.w j) v.regime) {T : ℝ} (m₀ : Booked bills T)
    (pick : Request (2 * f.π.a) a.d → b.plan.Active → Choices st.formats tf)
    (levels : Request (2 * f.π.a) a.d → b.plan.Active → ϑ → ℕ) (top : ℕ)
    (hl : ∀ ν y t, levels ν y t ≤ top) (ξc : r.P.Cover Bᵣ.ring →+* ℂ)
    (ν : Request (2 * f.π.a) a.d) (y : b.plan.Active) :
    (seedSpreadFrames F b m₀ pick levels top hl ξc).five ν y = m₀.templates (ν, pick ν y) :=
  rfl

set_option maxHeartbeats 400000 in
set_option linter.unusedSectionVars false in
set_option genInjectivity false in
set_option genSizeOfSpec false in
/-- **The choices at one packet**: the common choices issued by `Charges.OnPacket` on the
seed spread at some cost and delay, the ordinary banks with their origin, both H banks and
their slices, and what the producers of the banks record of them.
The propositions among the fields are wrapped in `PLift`, so that their projections are
definitions: as theorems, each would carry the whole parameter list in its statement, and
writing the `.olean` scans every theorem statement (about a minute each here). -/
structure PacketChoices (F : Ls.Frames Λ) {j : ℕ} (w₀ : Charges q j) {T : ℝ}
    (m₀ : Booked bills T) (G₁ : ℕ → ℝ) (b₀ : PreparedPlan a.r q.E z.B q.t (q.w j) v.regime)
    {i : ℕ} (hi : b₀.plan.threshold ≤ i)
    (P : Packet a.r q.E q.D z.B (OrdinaryLevels.refineOpens q.Xp q.Hl (q.U₀ j)).W
      q.t i (q.w j).w.q)
    (pick : Request (2 * f.π.a) a.d → b₀.plan.Active → Choices st.formats tf)
    (levels : Request (2 * f.π.a) a.d → b₀.plan.Active → ϑ → ℕ) (top : ℕ)
    (hl : ∀ ν y t, levels ν y t ≤ top) (ξc : r.P.Cover Bᵣ.ring →+* ℂ) (lifts : ℕ+)
    (r₀ : ℕ) (charge : ℝ) (V₀ : IntermediateField ℚ qbar) [FiniteDimensional ℚ V₀]
    (OrdOk : ∀ c : b₀.DirectCommon (SpreadSheets.Base (r.P.fromSpread Bᵣ.ring)) lifts i hi P
      a.d, ∀ o : c.Ordinary, c.Origin o → Prop)
    (HOk : ∀ c : b₀.DirectCommon (SpreadSheets.Base (r.P.fromSpread Bᵣ.ring)) lifts i hi P
      a.d, c.Ordinary → c.HBlocks (Division.Slots e.Y e.Y f.π.a) r₀ charge V₀ → Prop) where
  common : b₀.DirectCommon (SpreadSheets.Base (r.P.fromSpread Bᵣ.ring)) lifts i hi P a.d
  issued : PLift (∃ cost delay, SeedIssued F w₀ m₀ G₁ b₀ hi P pick levels top hl ξc cost delay
    common)
  ordinary : common.Ordinary
  origin : common.Origin ordinary
  blocks : common.HBlocks (Division.Slots e.Y e.Y f.π.a) r₀ charge V₀
  slices : PLift (PreparedPlan.DirectCommon.Slices ordinary blocks e.g.roof)
  ordOk : PLift (OrdOk common ordinary origin)
  hOk : PLift (HOk common ordinary blocks)

set_option maxHeartbeats 400000 in
set_option linter.unusedSectionVars false in
/-- The spread of the common choices is the seed spread, in the form of the ledger. -/
private theorem PacketChoices.spread_eq {F : Ls.Frames Λ} {j : ℕ} {w₀ : Charges q j} {T : ℝ}
    {m₀ : Booked bills T} {G₁ : ℕ → ℝ} {b₀ : PreparedPlan a.r q.E z.B q.t (q.w j) v.regime}
    {i : ℕ} {hi : b₀.plan.threshold ≤ i}
    {P : Packet a.r q.E q.D z.B (OrdinaryLevels.refineOpens q.Xp q.Hl (q.U₀ j)).W
      q.t i (q.w j).w.q}
    {pick : Request (2 * f.π.a) a.d → b₀.plan.Active → Choices st.formats tf}
    {levels : Request (2 * f.π.a) a.d → b₀.plan.Active → ϑ → ℕ} {top : ℕ}
    {hl : ∀ ν y t, levels ν y t ≤ top} {ξc : r.P.Cover Bᵣ.ring →+* ℂ} {lifts : ℕ+}
    {r₀ : ℕ} {charge : ℝ} {V₀ : IntermediateField ℚ qbar} [FiniteDimensional ℚ V₀]
    {OrdOk : ∀ c : b₀.DirectCommon (SpreadSheets.Base (r.P.fromSpread Bᵣ.ring)) lifts i hi P
      a.d, ∀ o : c.Ordinary, c.Origin o → Prop}
    {HOk : ∀ c : b₀.DirectCommon (SpreadSheets.Base (r.P.fromSpread Bᵣ.ring)) lifts i hi P
      a.d, c.Ordinary → c.HBlocks (Division.Slots e.Y e.Y f.π.a) r₀ charge V₀ → Prop}
    (x : PacketChoices F w₀ m₀ G₁ b₀ hi P pick levels top hl ξc lifts r₀ charge V₀ OrdOk HOk) :
    x.common.spread = (SeedLines.AtOrder.issueFactors Ls (fun _ _ => F.frames) levels
      (fun _ _ => (Ls.family F.frames).orderUpTo top)
      (fun ν y t => Ls.dvd_orderUpTo F.frames (levels ν y) (hl ν y) t)
      (fun ν y => m₀.templates (ν, pick ν y))).family.spread ξc := by
  obtain ⟨_, _, h⟩ := x.issued.down
  exact h.1

variable (s : SeedSite r C Ls F Menus (SeedFrames.bottomProduct F.frames 1).val z)
  {T₀ : ℕ → ℝ} (books : ∀ j, Booked bills (T₀ j))
  (Pre : ∀ j, Charges q j → (ℕ → ℝ) → PreparedPlan a.r q.E z.B q.t (q.w j) v.regime → Prop)
  (pick : ∀ j (g : PricePlan a.r q.E z.B q.t (q.w j)) (i : ℕ), g.threshold ≤ i →
    Packet a.r q.E q.D z.B (OrdinaryLevels.refineOpens q.Xp q.Hl (q.U₀ j)).W
      q.t i (q.w j).w.q → Request (2 * f.π.a) a.d → g.Active → Choices st.formats tf)
  (top : ℕ → ℕ)
  (levels : ∀ j (g : PricePlan a.r q.E z.B q.t (q.w j)) (i : ℕ), g.threshold ≤ i →
    Packet a.r q.E q.D z.B (OrdinaryLevels.refineOpens q.Xp q.Hl (q.U₀ j)).W
      q.t i (q.w j).w.q → Request (2 * f.π.a) a.d → g.Active → ϑ → ℕ)
  (hlev : ∀ j g i hi P ν y t, 1 ≤ levels j g i hi P ν y t ∧ levels j g i hi P ν y t ≤ top i)
  (ξc : r.P.Cover Bᵣ.ring →+* ℂ) (lifts : ℕ+) (r₀ : ℕ)
  (V₀ : IntermediateField ℚ qbar) [FiniteDimensional ℚ V₀] (Extra : ℕ → ℕ → Prop)
  (OrdOk : ∀ j (b : PreparedPlan a.r q.E z.B q.t (q.w j) v.regime) i
    (hi : b.plan.threshold ≤ i) (P : Packet a.r q.E q.D z.B
      (OrdinaryLevels.refineOpens q.Xp q.Hl (q.U₀ j)).W q.t i (q.w j).w.q)
      (Ce : ∀ l : P.Label, MarkedCentres.Centre P l q.Hl)
      (_ : SeedPoints Ls s.patch s.right s.Y a.r P Ce s.R₀' s.ε s.δ' F.frames (fun _ => 1)
        (fun _ => le_rfl) (SeedFrames.bottomProduct F.frames 1).val)
    (c : b.DirectCommon (SpreadSheets.Base (r.P.fromSpread Bᵣ.ring)) lifts i hi P a.d)
    (o : c.Ordinary), c.Origin o → Prop)
  (HOk : ∀ j (b : PreparedPlan a.r q.E z.B q.t (q.w j) v.regime) i
    (hi : b.plan.threshold ≤ i) (P : Packet a.r q.E q.D z.B
      (OrdinaryLevels.refineOpens q.Xp q.Hl (q.U₀ j)).W q.t i (q.w j).w.q)
      (Ce : ∀ l : P.Label, MarkedCentres.Centre P l q.Hl)
      (_ : SeedPoints Ls s.patch s.right s.Y a.r P Ce s.R₀' s.ε s.δ' F.frames (fun _ => 1)
        (fun _ => le_rfl) (SeedFrames.bottomProduct F.frames 1).val)
    (c : b.DirectCommon (SpreadSheets.Base (r.P.fromSpread Bᵣ.ring)) lifts i hi P a.d),
    c.Ordinary → c.HBlocks (Division.Slots e.Y e.Y f.π.a) r₀ (TorusLevels.ruleCharge s.Q).value
      V₀ → Prop)


set_option maxHeartbeats 400000 in
set_option linter.unusedSectionVars false in
set_option genInjectivity false in
set_option genSizeOfSpec false in
/-- **The choices of a registered seed design** on the site `s`, the books, the picked
choices and the marking levels. The plans are prepared with the site's conclusion and
`Extra` at every admitted stage, and `Pre` records what else the preparation says of each
plan. At every packet and family of centres the receipt points are chosen first, and the
choices are those of `PacketChoices` with `HOk` at exactly these points. As in
`PacketChoices`, the propositions among the fields are wrapped in `PLift`. -/
structure SeedChoices where
  w : ∀ j, Charges q j
  G₁ : ℕ → ℕ → ℝ
  b : ∀ j, PreparedPlan a.r q.E z.B q.t (q.w j) v.regime
  grows : PLift (Tendsto (fun j => (b j).plan.depth) atTop atTop)
  onPacket : PLift (∀ j, (w j).OnPacket (books j) (G₁ j) (b j))
  pre : PLift (∀ j, Pre j (w j) (G₁ j) (b j))
  ready : PLift (∀ j i, (b j).plan.threshold ≤ i → s.Ready q j i ∧ Extra j i)
  hlifts : PLift ((lifts : ℕ) = Module.finrank (Localization.Away r.P.d) (r.P.Cover Bᵣ.ring))
  points : ∀ j i, (b j).plan.threshold ≤ i →
    ∀ (P : Packet a.r q.E q.D z.B (OrdinaryLevels.refineOpens q.Xp q.Hl (q.U₀ j)).W
      q.t i (q.w j).w.q) (Ce : ∀ l : P.Label, MarkedCentres.Centre P l q.Hl),
      SeedPoints Ls s.patch s.right s.Y a.r P Ce s.R₀' s.ε s.δ' F.frames (fun _ => 1)
        (fun _ => le_rfl) C₁
  packet : ∀ j i (hi : (b j).plan.threshold ≤ i),
    MarkedLimits.Accurate a.r q.D (b j).plan.watch i →
    ∀ (P : Packet a.r q.E q.D z.B (OrdinaryLevels.refineOpens q.Xp q.Hl (q.U₀ j)).W
      q.t i (q.w j).w.q) (Ce : ∀ l : P.Label, MarkedCentres.Centre P l q.Hl),
      PacketChoices F (w j) (books j) (G₁ j) (b j) hi P (pick j (b j).plan i hi P)
        (levels j (b j).plan i hi P) (top i) (fun ν y t => (hlev j (b j).plan i hi P ν y t).2)
        ξc lifts r₀ (TorusLevels.ruleCharge s.Q).value V₀
        (OrdOk j (b j) i hi P Ce (points j i hi P Ce))
        (HOk j (b j) i hi P Ce (points j i hi P Ce))

set_option linter.unusedSectionVars false in
/-- **The ordinary banks** (input of `SeedSite.choices`). For every plan prepared on the
books, at every admitted stage of it at which the site's conclusion and `Extra` hold, every
packet, family of centres `Ce` and receipt points `pts`: past some delay, the common choices
issued on the seed spread have ordinary banks with an origin satisfying `OrdOk` at `Ce` and
`pts`. -/
def OrdinaryBanks : Prop :=
  ∀ j w₀ G₁ (b : PreparedPlan a.r q.E z.B q.t (q.w j) v.regime),
    w₀.OnPacket (books j) G₁ b → Pre j w₀ G₁ b →
    ∀ i (hi : b.plan.threshold ≤ i), s.Ready q j i ∧ Extra j i →
    MarkedLimits.Accurate a.r q.D b.plan.watch i →
    ∀ (P : Packet a.r q.E q.D z.B (OrdinaryLevels.refineOpens q.Xp q.Hl (q.U₀ j)).W
      q.t i (q.w j).w.q) (Ce : ∀ l : P.Label, MarkedCentres.Centre P l q.Hl)
      (pts : SeedPoints Ls s.patch s.right s.Y a.r P Ce s.R₀' s.ε s.δ' F.frames (fun _ => 1)
        (fun _ => le_rfl) C₁),
    ∃ delayO : ℕ → ℕ, ∀ delay, delayO ≤ delay → ∀ cost
      (c : b.DirectCommon (SpreadSheets.Base (r.P.fromSpread Bᵣ.ring)) lifts i hi P a.d),
      SeedIssued F w₀ (books j) G₁ b hi P (pick j b.plan i hi P) (levels j b.plan i hi P)
        (top i) (fun ν y t => (hlev j b.plan i hi P ν y t).2) ξc cost delay c →
      Nonempty (Σ o : c.Ordinary, Σ' g : c.Origin o, OrdOk j b i hi P Ce pts c o g)

set_option linter.unusedSectionVars false in
/-- **The H banks** (input of `SeedSite.choices`). In the same situation as
`OrdinaryBanks`: past some delay, for the common choices issued on the seed spread and any
ordinary banks with an origin, both H banks satisfying `HOk` and covering the slices. `HOk`
sees the family of centres `Ce` and the receipt points `pts` of the packet, which are given
before the delay; `SeedSite.choices` passes the points `D.points` of the design. -/
def HBanks : Prop :=
  ∀ j w₀ G₁ (b : PreparedPlan a.r q.E z.B q.t (q.w j) v.regime),
    w₀.OnPacket (books j) G₁ b → Pre j w₀ G₁ b →
    ∀ i (hi : b.plan.threshold ≤ i), s.Ready q j i ∧ Extra j i →
    MarkedLimits.Accurate a.r q.D b.plan.watch i →
    ∀ (P : Packet a.r q.E q.D z.B (OrdinaryLevels.refineOpens q.Xp q.Hl (q.U₀ j)).W
      q.t i (q.w j).w.q) (Ce : ∀ l : P.Label, MarkedCentres.Centre P l q.Hl)
      (pts : SeedPoints Ls s.patch s.right s.Y a.r P Ce s.R₀' s.ε s.δ' F.frames (fun _ => 1)
        (fun _ => le_rfl) C₁),
    ∃ delayH : ℕ → ℕ, ∀ delay, delayH ≤ delay → ∀ cost
      (c : b.DirectCommon (SpreadSheets.Base (r.P.fromSpread Bᵣ.ring)) lifts i hi P a.d),
      SeedIssued F w₀ (books j) G₁ b hi P (pick j b.plan i hi P) (levels j b.plan i hi P)
        (top i) (fun ν y t => (hlev j b.plan i hi P ν y t).2) ξc cost delay c →
      ∀ o : Σ o : c.Ordinary, c.Origin o,
      ∃ h : c.HBlocks (Division.Slots e.Y e.Y f.π.a) r₀ (TorusLevels.ruleCharge s.Q).value V₀,
        HOk j b i hi P Ce pts c o.1 h ∧ PreparedPlan.DirectCommon.Slices o.1 h e.g.roof

set_option linter.unusedSectionVars false in
/-- **The seat of the ordinary banks at a packet** (section-manager #558168): the frame pages
of the price menu, whose formats the quote of the source terms `st` reserved before the sample
(`OrdinarySeat.res`), with the family of centres `Ce` and the receipt points `pts` of the
packet. What the producer of the ordinary banks records (`SeedRules.ordOk`) sees the seat;
later data of the seat go here, so that the signature of `ordOk` stays. -/
structure OrdinarySeat (st : SourceTerms) {j i : ℕ} (P : Packet a.r q.E q.D z.B
    (OrdinaryLevels.refineOpens q.Xp q.Hl (q.U₀ j)).W q.t i (q.w j).w.q) where
  /-- The frame pages of the price menu. -/
  pages : FramePages.{0}
  /-- The source terms of the quote are those of the pages. -/
  terms : PLift (st = SourceTerms.of_frames z pages 6)
  /-- The family of centres of the packet. -/
  Ce : ∀ l : P.Label, MarkedCentres.Centre P l q.Hl
  /-- The receipt points of the packet. -/
  pts : SeedPoints Ls s.patch s.right s.Y a.r P Ce s.R₀' s.ε s.δ' F.frames (fun _ => 1)
    (fun _ => le_rfl) C₁

set_option linter.unusedSectionVars false in
/-- The reservation of a seat at the quote `rq`: the reservation of the quote, at the formats of
the pages. It is made before the sample. -/
def OrdinarySeat.res {st : SourceTerms} (rq : Quoted z st v) {j i : ℕ}
    {P : Packet a.r q.E q.D z.B (OrdinaryLevels.refineOpens q.Xp q.Hl (q.U₀ j)).W q.t i
      (q.w j).w.q} (x : OrdinarySeat s st P) :
    (SourceTerms.of_frames z x.pages 6).formats.Reservation (2 * f.π.a) a.d a.r.window.toBand
      z.hδ (JointPlan.Frame.sourceCap_nonneg (S := u.shape) (width := u.band.width)
        (t := z.t₀) (ε := a.r.window.lambda₀)) (SourceTerms.of_frames z x.pages 6).L :=
  x.terms.down ▸ rq.reservation

variable {s books Pre pick top levels hlev ξc lifts r₀ V₀ Extra OrdOk HOk}

set_option maxHeartbeats 400000 in
set_option linter.unusedSectionVars false in
/-- The registered design of the choices. Every receipt uses the levels of its packet,
the common order up to `top` and the spread identity of its common choices. -/
def SeedChoices.design
    (D : SeedChoices s books Pre pick top levels hlev ξc lifts r₀ V₀ Extra OrdOk HOk) :
    RegisteredDesign q v :=
  RegisteredDesign.mk (C := r) (lines := Ls) (B := s.patch) (H₀ := s.right) (Y := s.Y)
    (R₀ := s.R₀') (ε := s.ε) (δ := s.δ') (F := F.frames) (lifts := lifts) (r₀ := r₀)
    (charge := (TorusLevels.ruleCharge s.Q).value) (V₀ := V₀)
    { lists := D.b
      grows := D.grows.down
      common := fun j i hi hw P Ce => (D.packet j i hi hw P Ce).common
      ordinary := fun j i hi hw P Ce => (D.packet j i hi hw P Ce).ordinary
      blocks := fun j i hi hw P Ce => (D.packet j i hi hw P Ce).blocks
      slices := fun j i hi hw P Ce => (D.packet j i hi hw P Ce).slices.down }
    (fun j i hi hw P Ce => (D.packet j i hi hw P Ce).origin) s.imm D.hlifts.down
    fun n i hi hw P Ce =>
    { points := D.points n i hi P Ce
      levels := levels n (D.b n).plan i hi P
      e := fun _ _ => (Ls.family F.frames).orderUpTo (top i)
      he := fun ν y t => Ls.dvd_orderUpTo F.frames (levels n (D.b n).plan i hi P ν y)
        ((fun ν y t => (hlev n (D.b n).plan i hi P ν y t).2) ν y) t
      hb := fun ν y t => (hlev n (D.b n).plan i hi P ν y t).1
      dvd := fun _ _ => (Ls.family F.frames).orderUpTo_dvd_two_pow (top i)
      five := fun ν y => (books n).templates (ν, pick n (D.b n).plan i hi P ν y)
      ξc := ξc
      spread := (D.packet n i hi hw P Ce).spread_eq
      E₀ := ⊤
      hE := fun _ => IntermediateField.mem_top
      E₁ := ⊤ }

set_option maxHeartbeats 400000 in
set_option linter.unusedSectionVars false in
/-- **Seed choices exist.** The plans are those of the price inputs (`prep`, e.g.
`prepare_charges`), with the site's conclusion as the condition at every admitted stage.
At each packet and family of centres the common choices are those of `Charges.OnPacket`
on the seed spread, at a delay past both bank thresholds. The auxiliary chart centres of
the receipts are those of one lift `u₀` under one embedding `χ₀`. The inputs still missing are
`ordinary` (`OrdinaryBanks`), `hbanks` (`HBanks`) and `pair` (the lift pairings of each
packet). Both banks may use the site's conclusion and `Extra` at the stage. -/
private theorem SeedSite.choices (hF : TorusCharts.Contains q.E s.Q.ground.F)
    (hextra : ∀ j, ∀ᶠ i in atTop, Extra j i)
    (χ₀ : k →+* qbar) (u₀ : Sol r.P.zeroPoint (r.P.Cover Bᵣ.ring))
    (prep : ∀ ok : ℕ → ℕ → Prop, (∀ j, ∀ᶠ i in atTop, ok j i) →
      ∃ (w' : ∀ j, Charges q j) (G₁ : ℕ → ℕ → ℝ)
        (b : ∀ j, PreparedPlan a.r q.E z.B q.t (q.w j) v.regime),
        Tendsto (fun j => (b j).plan.depth) atTop atTop ∧
        ∀ j, (w' j).OnPacket (books j) (G₁ j) (b j) ∧ Pre j (w' j) (G₁ j) (b j) ∧
          ∀ i, (b j).plan.threshold ≤ i → ok j i)
    (hlifts : (lifts : ℕ) =
      Module.finrank (Localization.Away r.P.d) (r.P.Cover Bᵣ.ring))
    (ordinary : OrdinaryBanks s books Pre pick top levels hlev ξc lifts Extra OrdOk)
    (hbanks : HBanks s books Pre pick top levels hlev ξc lifts r₀ V₀ Extra HOk)
    (pair : ∀ j i (P : Packet a.r q.E q.D z.B
        (OrdinaryLevels.refineOpens q.Xp q.Hl (q.U₀ j)).W q.t i (q.w j).w.q)
      (Ce : ∀ l : P.Label, MarkedCentres.Centre P l q.Hl)
      (hdv : ∀ l, IsUnit ((Ce l).g.q (a.r.level i) r.P.d)),
      Nonempty (PacketPairing P Ce hdv)) :
    Nonempty (SeedChoices s books Pre pick top levels hlev ξc lifts r₀ V₀ Extra OrdOk HOk) := by
  obtain ⟨w', G₁, b, grows, hb⟩ := prep (fun j i => s.Ready q j i ∧ Extra j i)
    (fun j => (s.receivers q hF j).and (hextra j))
  have hpts := fun n i (hi : (b n).plan.threshold ≤ i) P Ce =>
    s.seedPoints χ₀ u₀ ((hb n).2.2 i hi).1 P Ce (pair n i P Ce)
  have hcom : ∀ j i (hi : (b j).plan.threshold ≤ i)
      (hw : MarkedLimits.Accurate a.r q.D (b j).plan.watch i)
      (P : Packet a.r q.E q.D z.B (OrdinaryLevels.refineOpens q.Xp q.Hl (q.U₀ j)).W
        q.t i (q.w j).w.q) (Ce : ∀ l : P.Label, MarkedCentres.Centre P l q.Hl),
      Nonempty (PacketChoices F (w' j) (books j) (G₁ j) (b j) hi P (pick j (b j).plan i hi P)
        (levels j (b j).plan i hi P) (top i) (fun ν y t => (hlev j (b j).plan i hi P ν y t).2)
        ξc lifts r₀ (TorusLevels.ruleCharge s.Q).value V₀
        (OrdOk j (b j) i hi P Ce (Classical.choice (hpts j i hi P Ce)))
        (HOk j (b j) i hi P Ce (Classical.choice (hpts j i hi P Ce)))) := by
    intro j i hi hw P Ce
    obtain ⟨dO, hO⟩ := ordinary j (w' j) (G₁ j) (b j) (hb j).1 (hb j).2.1 i hi
      ((hb j).2.2 i hi) hw P Ce (Classical.choice (hpts j i hi P Ce))
    obtain ⟨dH, hH⟩ := hbanks j (w' j) (G₁ j) (b j) (hb j).1 (hb j).2.1 i hi
      ((hb j).2.2 i hi) hw P Ce (Classical.choice (hpts j i hi P Ce))
    obtain ⟨cost, -, hd⟩ := (hb j).1.issued hi P (SpreadSheets.Base (r.P.fromSpread Bᵣ.ring))
      lifts (seedSpreadFrames F (b j) (books j) (pick j (b j).plan i hi P)
        (levels j (b j).plan i hi P) (top i) (fun ν y t => (hlev j (b j).plan i hi P ν y t).2)
        ξc) (pick j (b j).plan i hi P) (fun ν y => seedSpreadFrames_five F _ _ _ _ _ _ _ ν y)
    obtain ⟨c, hc⟩ := hd (dO ⊔ dH)
    obtain ⟨⟨o, g, hg⟩⟩ := hO (dO ⊔ dH) le_sup_left cost c hc
    obtain ⟨h, hh, hs⟩ := hH (dO ⊔ dH) le_sup_right cost c hc ⟨o, g⟩
    exact ⟨{ common := c
             issued := ⟨⟨cost, _, hc⟩⟩
             ordinary := o
             origin := g
             blocks := h
             slices := ⟨hs⟩
             ordOk := ⟨hg⟩
             hOk := ⟨hh⟩ }⟩
  exact ⟨{ w := w', G₁ := G₁, b := b, grows := ⟨grows⟩
           onPacket := ⟨fun j => (hb j).1⟩
           pre := ⟨fun j => (hb j).2.1⟩
           ready := ⟨fun j => (hb j).2.2⟩
           hlifts := ⟨hlifts⟩
           packet := fun j i hi hw P Ce => Classical.choice (hcom j i hi hw P Ce)
           points := fun n i hi P Ce => Classical.choice (hpts n i hi P Ce) }⟩

set_option linter.unusedSectionVars false in
/-- What `PriceInputs.prepare` says of the `j`-th plan besides `OnPacket` and the stage
condition: the charges are those of the inputs at a larger envelope, the plan is a delay of
the registered base plan and fits it, its trace is controlled in the region of the inputs,
and from the threshold on the rates are paid and the region is uniform and contains both
windows. -/
def PriceInputs.Prepared {cert : PriceCert v st tf} (d : PriceInputs q cert) (j : ℕ)
    (w : Charges q j) (G₁ : ℕ → ℝ) (b : PreparedPlan a.r q.E z.B q.t (q.w j) v.regime) :
    Prop :=
  ∃ env : Envelope, w = (d.w j).withEnvelope env ∧
    let T := w.lists (d.books j)
    let n := Prescription.limit T.sizes
    let g := T.plan.base T.Λ v.regime (max j T.floor) n
    (d.w j).base.env.F ≤ env.F ∧
    b.trace = MarkedCatalogue.TraceBounds.ofControl (d.R j) d.hC d.hc
      (d.Emax j b.plan.env.F) ∧
    (∃ I C', b.plan = (g.register T.Λ v.regime n).delayFor I C') ∧
    T.plan.Fits T.Λ v.regime (max j T.floor) n b.plan ∧
    ∃ A > (0 : ℝ), ∀ i, b.plan.threshold ≤ i →
      let k : ℝ := a.r.round.k i
      (d.rates j).Paid k (G₁ i) ∧ d.bound ≤ k ^ d.ε ∧
      (d.R j).Uniform a.r.window.toBand k d.C d.c₀ A ∧
      ∀ α σ, a.r.window.admits α σ → (d.R j).ContainsBoth (d.C * k) (d.c₀ * k ^ σ)

set_option linter.unusedSectionVars false in
/-- `PriceInputs.prepare` in the form of `prep` of `SeedSite.choices`, with
`PriceInputs.Prepared` as the record of each plan. -/
private theorem PriceInputs.prepared {cert : PriceCert v st tf} (d : PriceInputs q cert)
    (ok : ℕ → ℕ → Prop) (late : ∀ j, ∀ᶠ i in atTop, ok j i) :
    ∃ (w' : ∀ j, Charges q j) (G₁ : ℕ → ℕ → ℝ)
      (b : ∀ j, PreparedPlan a.r q.E z.B q.t (q.w j) v.regime),
      Tendsto (fun j => (b j).plan.depth) atTop atTop ∧
      ∀ j, (w' j).OnPacket (d.books j) (G₁ j) (b j) ∧ d.Prepared j (w' j) (G₁ j) (b j) ∧
        ∀ i, (b j).plan.threshold ≤ i → ok j i := by
  obtain ⟨env, G₁, b, ht, h⟩ := d.prepare ok late
  refine ⟨fun j => (d.w j).withEnvelope (env j), G₁, b, ht, fun j => ?_⟩
  obtain ⟨hF, htr, hreg, hfit, hon, A, hA, hi⟩ := h j
  exact ⟨hon, ⟨env j, rfl, hF, htr, hreg, hfit, A, hA, fun i hi' => (hi i hi').2⟩,
    fun i hi' => (hi i hi').1⟩

variable (r C Ls F Menus) in
set_option linter.unusedSectionVars false in
set_option genInjectivity false in
set_option genSizeOfSpec false in
/-- **The rules of the seed designs**, chosen once for all stages and working boxes: the
complex embedding of the cover read by every spread, the number of lifts, the field of the
H labels, which price inputs of a model are admitted, the extra stage condition, and what
the producers of the ordinary and H banks record of them (`OrdOk`, `HOk`). -/
structure SeedRules where
  /-- The complex embedding of the cover read by every spread. -/
  ξc : r.P.Cover Bᵣ.ring →+* ℂ
  /-- The number of lifts, the rank of the cover. -/
  lifts : ℕ+
  hlifts : (lifts : ℕ) = Module.finrank (Localization.Away r.P.d) (r.P.Cover Bᵣ.ring)
  /-- The field of the H labels. -/
  V₀ : IntermediateField ℚ qbar
  [finite : FiniteDimensional ℚ V₀]
  /-- The admitted price inputs of a model. -/
  inputs : ∀ {a : StageAt e} {u : RegisterAt a} {z : LocalAt u} {q : WorkingAt z}
    {v : BudgetAt z}, ModelCert r C Ls F Menus (SeedFrames.bottomProduct F.frames 1).val q →
    ∀ {st : SourceTerms} {tf : ScalarFormats} {cert : PriceCert v st tf},
      PriceInputs q cert → Prop
  /-- The extra condition on the admitted stages, eventually true for admitted inputs. -/
  extra : ∀ {a : StageAt e} {u : RegisterAt a} {z : LocalAt u} {q : WorkingAt z}
    {v : BudgetAt z}, ModelCert r C Ls F Menus (SeedFrames.bottomProduct F.frames 1).val q →
    ∀ {st : SourceTerms} {tf : ScalarFormats} {cert : PriceCert v st tf},
      PriceInputs q cert → ℕ → ℕ → Prop
  /-- The frame pages of the price menu of a model. -/
  pages : ∀ {a : StageAt e} {u : RegisterAt a} {z : LocalAt u} {q : WorkingAt z},
    ModelCert r C Ls F Menus (SeedFrames.bottomProduct F.frames 1).val q → FramePages.{0}
  /-- The admitted price inputs have the source terms of the pages of the model. -/
  terms : ∀ {a : StageAt e} {u : RegisterAt a} {z : LocalAt u} {q : WorkingAt z}
    {v : BudgetAt z} (m : ModelCert r C Ls F Menus (SeedFrames.bottomProduct F.frames 1).val q)
    {st : SourceTerms} {tf : ScalarFormats} {cert : PriceCert v st tf}
    (ins : PriceInputs q cert), inputs m ins → st = SourceTerms.of_frames z (pages m) 6
  /-- What the producer of the ordinary banks records of them and their origin, at the seat of
  the packet: the pages of the price with the reservation `seat.res cert.quote`, the centres
  and the receipt points. -/
  ordOk : ∀ {a : StageAt e} {u : RegisterAt a} {z : LocalAt u} {q : WorkingAt z}
    {v : BudgetAt z} (m : ModelCert r C Ls F Menus (SeedFrames.bottomProduct F.frames 1).val q)
    {st : SourceTerms} {tf : ScalarFormats} {cert : PriceCert v st tf},
      PriceInputs q cert →
    ∀ j (b : PreparedPlan a.r q.E z.B q.t (q.w j) v.regime) i (hi : b.plan.threshold ≤ i)
      (P : Packet a.r q.E q.D z.B (OrdinaryLevels.refineOpens q.Xp q.Hl (q.U₀ j)).W
        q.t i (q.w j).w.q), OrdinarySeat m.site st P →
      ∀ (c : b.DirectCommon (SpreadSheets.Base (r.P.fromSpread Bᵣ.ring)) lifts i hi P a.d)
        (o : c.Ordinary), c.Origin o → Prop
  /-- What the producer of the H banks records of them, at the family of centres and the
  receipt points of the packet. -/
  hOk : ∀ {a : StageAt e} {u : RegisterAt a} {z : LocalAt u} {q : WorkingAt z}
    {v : BudgetAt z} (m : ModelCert r C Ls F Menus (SeedFrames.bottomProduct F.frames 1).val q)
    {st : SourceTerms} {tf : ScalarFormats} {cert : PriceCert v st tf}
    (d : PriceInputs q cert),
    ∀ j (b : PreparedPlan a.r q.E z.B q.t (q.w j) v.regime) i (hi : b.plan.threshold ≤ i)
      (P : Packet a.r q.E q.D z.B (OrdinaryLevels.refineOpens q.Xp q.Hl (q.U₀ j)).W
        q.t i (q.w j).w.q) (Ce : ∀ l : P.Label, MarkedCentres.Centre P l q.Hl)
      (_ : SeedPoints Ls m.site.patch m.site.right m.site.Y a.r P Ce m.site.R₀' m.site.ε
        m.site.δ' F.frames (fun _ => 1) (fun _ => le_rfl)
        (SeedFrames.bottomProduct F.frames 1).val)
      (c : b.DirectCommon (SpreadSheets.Base (r.P.fromSpread Bᵣ.ring)) lifts i hi P a.d),
      c.Ordinary → c.HBlocks (Division.Slots e.Y e.Y f.π.a) d.r₀
        (TorusLevels.ruleCharge m.site.Q).value V₀ → Prop

attribute [local instance] SeedRules.finite

set_option linter.unusedSectionVars false in
/-- `ordOk` at admitted inputs, at the seat of each packet: the pages of the model with the
reservation of the quote, the centres and the receipt points. -/
abbrev SeedRules.seatedOk (R : SeedRules r C Ls F Menus) {a : StageAt e} {u : RegisterAt a}
    {z : LocalAt u} {q : WorkingAt z} {v : BudgetAt z}
    (m : ModelCert r C Ls F Menus (SeedFrames.bottomProduct F.frames 1).val q)
    {st : SourceTerms} {tf : ScalarFormats} {cert : PriceCert v st tf}
    (ins : PriceInputs q cert) (hin : R.inputs m ins) :
    ∀ j (b : PreparedPlan a.r q.E z.B q.t (q.w j) v.regime) i (hi : b.plan.threshold ≤ i)
      (P : Packet a.r q.E q.D z.B (OrdinaryLevels.refineOpens q.Xp q.Hl (q.U₀ j)).W
        q.t i (q.w j).w.q) (Ce : ∀ l : P.Label, MarkedCentres.Centre P l q.Hl),
      SeedPoints Ls m.site.patch m.site.right m.site.Y a.r P Ce m.site.R₀' m.site.ε m.site.δ'
        F.frames (fun _ => 1) (fun _ => le_rfl) (SeedFrames.bottomProduct F.frames 1).val →
      ∀ (c : b.DirectCommon (SpreadSheets.Base (r.P.fromSpread Bᵣ.ring)) R.lifts i hi P a.d)
        (o : c.Ordinary), c.Origin o → Prop :=
  fun j b i hi P Ce pts => R.ordOk m ins j b i hi P ⟨R.pages m, ⟨R.terms m ins hin⟩, Ce, pts⟩

set_option maxHeartbeats 400000 in
set_option linter.unusedSectionVars false in
/-- **The condition `ok` of the seed designs.** A registered design satisfies it if it is
the design of seed choices on the site of a model certificate of `q`, at admitted price
inputs of a price certificate of `v`: the books, the picked choices and the level `top` of
the inputs at every factor, the plans prepared from the inputs (`PriceInputs.Prepared`), the
H time order of the inputs, and the embedding, lifts, field and records of the rules. -/
def seedOk (R : SeedRules r C Ls F Menus) {a : StageAt e} {u : RegisterAt a}
    {z : LocalAt u} {q : WorkingAt z} {v : BudgetAt z} (d : RegisteredDesign q v) : Prop :=
  ∃ (m : ModelCert r C Ls F Menus (SeedFrames.bottomProduct F.frames 1).val q)
    (st : SourceTerms) (tf : ScalarFormats) (cert : PriceCert v st tf)
    (ins : PriceInputs q cert) (hin : R.inputs m ins)
    (D : SeedChoices m.site ins.books ins.Prepared ins.pick ins.top
      (fun _ _ i _ _ _ _ _ => ins.top i) (fun _ _ i _ _ _ _ _ => ⟨ins.top_pos i, le_rfl⟩)
      R.ξc R.lifts ins.r₀ R.V₀ (R.extra m ins) (R.seatedOk m ins hin) (R.hOk m ins)),
    D.design = d

/-- **The prices of the seed designs**: admitted price inputs of some price certificate
of `v` on the model `m`. With `price := seedPrice R`, `hprice` of `seed_make` is `id`. -/
def seedPrice (R : SeedRules r C Ls F Menus) {a : StageAt e} {u : RegisterAt a}
    {z : LocalAt u} (q : WorkingAt z)
    (m : ModelCert r C Ls F Menus (SeedFrames.bottomProduct F.frames 1).val q)
    (v : BudgetAt z) : Prop :=
  ∃ (st : SourceTerms) (tf : ScalarFormats) (cert : PriceCert v st tf)
    (ins : PriceInputs q cert), R.inputs m ins

set_option linter.unusedVariables false in
set_option maxHeartbeats 400000 in
set_option linter.unusedSectionVars false in
/-- **The statement of `make` for the seed designs.** Every price gives a registered design
satisfying `seedOk R`, the design of the seed choices on the site of the model at the admitted price
inputs (`SeedSite.choices`). The inputs still missing are `hprice` (admitted price inputs
from a price), `hextra`, `ordinary` (`OrdinaryBanks`), `hbanks` (`HBanks`) and `pair` (the
lift pairings of each packet). -/
def SeedMake (R : SeedRules r C Ls F Menus) : Prop :=
  ∀ (price : ∀ {a : StageAt e} {u : RegisterAt a} {z : LocalAt u} (q : WorkingAt z),
      ModelCert r C Ls F Menus (SeedFrames.bottomProduct F.frames 1).val q →
        BudgetAt z → Prop)
    (hprice : ∀ {a : StageAt e} {u : RegisterAt a} {z : LocalAt u} (q : WorkingAt z) m v,
      price q m v → seedPrice R q m v)
    (hextra : ∀ {a : StageAt e} {u : RegisterAt a} {z : LocalAt u} {q : WorkingAt z}
      {v : BudgetAt z} (m : ModelCert r C Ls F Menus (SeedFrames.bottomProduct F.frames 1).val q)
      {st : SourceTerms} {tf : ScalarFormats} {cert : PriceCert v st tf}
      (ins : PriceInputs q cert), R.inputs m ins → ∀ j, ∀ᶠ i in atTop, R.extra m ins j i)
    (χ₀ : k →+* qbar) (u₀ : Sol r.P.zeroPoint (r.P.Cover Bᵣ.ring))
    (ordinary : ∀ {a : StageAt e} {u : RegisterAt a} {z : LocalAt u} {q : WorkingAt z}
      {v : BudgetAt z} (m : ModelCert r C Ls F Menus (SeedFrames.bottomProduct F.frames 1).val q)
      {st : SourceTerms} {tf : ScalarFormats} {cert : PriceCert v st tf}
      (ins : PriceInputs q cert) (hin : R.inputs m ins),
      OrdinaryBanks m.site ins.books ins.Prepared ins.pick ins.top
        (fun _ _ i _ _ _ _ _ => ins.top i) (fun _ _ i _ _ _ _ _ => ⟨ins.top_pos i, le_rfl⟩)
        R.ξc R.lifts (R.extra m ins) (R.seatedOk m ins hin))
    (hbanks : ∀ {a : StageAt e} {u : RegisterAt a} {z : LocalAt u} {q : WorkingAt z}
      {v : BudgetAt z} (m : ModelCert r C Ls F Menus (SeedFrames.bottomProduct F.frames 1).val q)
      {st : SourceTerms} {tf : ScalarFormats} {cert : PriceCert v st tf}
      (ins : PriceInputs q cert), R.inputs m ins →
      HBanks m.site ins.books ins.Prepared ins.pick ins.top
        (fun _ _ i _ _ _ _ _ => ins.top i) (fun _ _ i _ _ _ _ _ => ⟨ins.top_pos i, le_rfl⟩)
        R.ξc R.lifts ins.r₀ R.V₀ (R.extra m ins) (R.hOk m ins))
    (pair : ∀ {a : StageAt e} {u : RegisterAt a} {z : LocalAt u} (q : WorkingAt z) j i
      (P : Packet a.r q.E q.D z.B (OrdinaryLevels.refineOpens q.Xp q.Hl (q.U₀ j)).W
        q.t i (q.w j).w.q) (Ce : ∀ l : P.Label, MarkedCentres.Centre P l q.Hl)
      (hdv : ∀ l, IsUnit ((Ce l).g.q (a.r.level i) r.P.d)),
      Nonempty (PacketPairing P Ce hdv)),
    ∀ {a : StageAt e} {u : RegisterAt a} {z : LocalAt u} (q : WorkingAt z) m (v : BudgetAt z),
      price q m v → ∃ d : RegisteredDesign q v, seedOk R d

set_option maxHeartbeats 400000 in
set_option linter.unusedSectionVars false in
/-- **`make` for the seed designs** (`SeedMake`): from the price, `hprice`, `hextra`, one lift
`u₀` under one embedding `χ₀`, the two bank inputs and the pairings, every price gives a
registered design satisfying `seedOk R`. -/
theorem seed_make (R : SeedRules r C Ls F Menus) : SeedMake R := by
  unfold SeedMake
  intro price hprice hextra χ₀ u₀ ordinary hbanks pair a u z q m v hp
  obtain ⟨st, tf, cert, ins, hin⟩ := hprice q m v hp
  obtain ⟨D⟩ := SeedSite.choices (s := m.site) (books := ins.books) (Pre := ins.Prepared)
    (pick := ins.pick) (top := ins.top) (levels := fun _ _ i _ _ _ _ _ => ins.top i)
    (hlev := fun _ _ i _ _ _ _ _ => ⟨ins.top_pos i, le_rfl⟩) (ξc := R.ξc) (lifts := R.lifts)
    (r₀ := ins.r₀) (V₀ := R.V₀) (Extra := R.extra m ins) (OrdOk := R.seatedOk m ins hin)
    (HOk := R.hOk m ins) m.contains_arc (hextra m ins hin) χ₀ u₀ ins.prepared R.hlifts
    (ordinary m ins hin) (hbanks m ins hin) (pair q)
  exact ⟨D.design, m, st, tf, cert, ins, hin, D, rfl⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 400000 in
set_option linter.unusedSectionVars false in
/-- **The statement of `make` for the seed designs at one stage**: `SeedMake` with all its
inputs at the stage `a` only. From `hextra`, one lift `u₀` under one embedding `χ₀`, the two
bank inputs and the pairings at `a`, every price of `seedPrice R` at `a` gives a registered
design satisfying `seedOk R`. A `def`, so that the `.olean` scans the long statement once. -/
def SeedMakeAt (R : SeedRules r C Ls F Menus) (a : StageAt e) : Prop :=
  ∀ (hextra : ∀ {u : RegisterAt a} {z : LocalAt u} {q : WorkingAt z}
      {v : BudgetAt z} (m : ModelCert r C Ls F Menus (SeedFrames.bottomProduct F.frames 1).val q)
      {st : SourceTerms} {tf : ScalarFormats} {cert : PriceCert v st tf}
      (ins : PriceInputs q cert), R.inputs m ins → ∀ j, ∀ᶠ i in atTop, R.extra m ins j i)
    (χ₀ : k →+* qbar) (u₀ : Sol r.P.zeroPoint (r.P.Cover Bᵣ.ring))
    (ordinary : ∀ {u : RegisterAt a} {z : LocalAt u} {q : WorkingAt z}
      {v : BudgetAt z} (m : ModelCert r C Ls F Menus (SeedFrames.bottomProduct F.frames 1).val q)
      {st : SourceTerms} {tf : ScalarFormats} {cert : PriceCert v st tf}
      (ins : PriceInputs q cert) (hin : R.inputs m ins),
      OrdinaryBanks m.site ins.books ins.Prepared ins.pick ins.top
        (fun _ _ i _ _ _ _ _ => ins.top i) (fun _ _ i _ _ _ _ _ => ⟨ins.top_pos i, le_rfl⟩)
        R.ξc R.lifts (R.extra m ins) (R.seatedOk m ins hin))
    (hbanks : ∀ {u : RegisterAt a} {z : LocalAt u} {q : WorkingAt z}
      {v : BudgetAt z} (m : ModelCert r C Ls F Menus (SeedFrames.bottomProduct F.frames 1).val q)
      {st : SourceTerms} {tf : ScalarFormats} {cert : PriceCert v st tf}
      (ins : PriceInputs q cert), R.inputs m ins →
      HBanks m.site ins.books ins.Prepared ins.pick ins.top
        (fun _ _ i _ _ _ _ _ => ins.top i) (fun _ _ i _ _ _ _ _ => ⟨ins.top_pos i, le_rfl⟩)
        R.ξc R.lifts ins.r₀ R.V₀ (R.extra m ins) (R.hOk m ins))
    (pair : ∀ {u : RegisterAt a} {z : LocalAt u} (q : WorkingAt z) j i
      (P : Packet a.r q.E q.D z.B (OrdinaryLevels.refineOpens q.Xp q.Hl (q.U₀ j)).W
        q.t i (q.w j).w.q) (Ce : ∀ l : P.Label, MarkedCentres.Centre P l q.Hl)
      (hdv : ∀ l, IsUnit ((Ce l).g.q (a.r.level i) r.P.d)),
      Nonempty (PacketPairing P Ce hdv)),
    ∀ {u : RegisterAt a} {z : LocalAt u} (q : WorkingAt z) m (v : BudgetAt z),
      seedPrice R q m v → ∃ d : RegisteredDesign q v, seedOk R d

set_option maxHeartbeats 400000 in
set_option linter.unusedSectionVars false in
/-- **`make` for the seed designs at one stage** (`SeedMakeAt`): `seed_make` with its inputs at
the stage `a` only, by the seed choices on the site of the model (`SeedSite.choices`). -/
theorem seed_make_at (R : SeedRules r C Ls F Menus) (a : StageAt e) : SeedMakeAt R a := by
  unfold SeedMakeAt
  intro hextra χ₀ u₀ ordinary hbanks pair u z q m v hp
  obtain ⟨st, tf, cert, ins, hin⟩ := hp
  obtain ⟨D⟩ := SeedSite.choices (s := m.site) (books := ins.books) (Pre := ins.Prepared)
    (pick := ins.pick) (top := ins.top) (levels := fun _ _ i _ _ _ _ _ => ins.top i)
    (hlev := fun _ _ i _ _ _ _ _ => ⟨ins.top_pos i, le_rfl⟩) (ξc := R.ξc) (lifts := R.lifts)
    (r₀ := ins.r₀) (V₀ := R.V₀) (Extra := R.extra m ins) (OrdOk := R.seatedOk m ins hin)
    (HOk := R.hOk m ins) m.contains_arc (hextra m ins hin) χ₀ u₀ ins.prepared R.hlifts
    (ordinary m ins hin) (hbanks m ins hin) (pair q)
  exact ⟨D.design, m, st, tf, cert, ins, hin, D, rfl⟩

end Coverage
end
end SectionConjecture.LogBound.TorusSelection
