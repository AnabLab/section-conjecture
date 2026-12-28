import SectionConjecture.LogBound.TorusSelection.SiteReceivers
import SectionConjecture.LogBound.TorusSelection.RegisteredDesign
import SectionConjecture.LogBound.TorusSelection.PreparedCosts
import SectionConjecture.LogBound.TorusLevels.IssuedReceiver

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
  {C : ArcChart l (fun g : e.Y => g.val)} {r : (Centre.Paths.jointPaths Dᵣ).OnCover sᵣ zᵣ σᵣ}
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
theorem SeedSite.seedPoints (s : SeedSite r C Ls F Menus C₁ z) {q : WorkingAt z} {j i : ℕ}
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
theorem Charges.OnPacket.issued {j : ℕ} {w₀ : Charges q j} {T : ℝ} {m₀ : Booked bills T}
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
theorem seedSpreadFrames_five (F : Ls.Frames Λ) {j : ℕ}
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
their slices, and what the producers of the banks record of them. -/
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
  issued : ∃ cost delay, SeedIssued F w₀ m₀ G₁ b₀ hi P pick levels top hl ξc cost delay common
  ordinary : common.Ordinary
  origin : common.Origin ordinary
  blocks : common.HBlocks (Division.Slots e.Y e.Y f.π.a) r₀ charge V₀
  slices : PreparedPlan.DirectCommon.Slices ordinary blocks e.g.roof
  ordOk : OrdOk common ordinary origin
  hOk : HOk common ordinary blocks

set_option maxHeartbeats 400000 in
set_option linter.unusedSectionVars false in
/-- The spread of the common choices is the seed spread, in the form of the ledger. -/
theorem PacketChoices.spread_eq {F : Ls.Frames Λ} {j : ℕ} {w₀ : Charges q j} {T : ℝ}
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
  obtain ⟨_, _, h⟩ := x.issued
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
    (c : b.DirectCommon (SpreadSheets.Base (r.P.fromSpread Bᵣ.ring)) lifts i hi P a.d)
    (o : c.Ordinary), c.Origin o → Prop)
  (HOk : ∀ j (b : PreparedPlan a.r q.E z.B q.t (q.w j) v.regime) i
    (hi : b.plan.threshold ≤ i) (P : Packet a.r q.E q.D z.B
      (OrdinaryLevels.refineOpens q.Xp q.Hl (q.U₀ j)).W q.t i (q.w j).w.q)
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
plan. At every packet and family of centres the choices are those of `PacketChoices`, and
the receipt points are those of the same packet. -/
structure SeedChoices where
  w : ∀ j, Charges q j
  G₁ : ℕ → ℕ → ℝ
  b : ∀ j, PreparedPlan a.r q.E z.B q.t (q.w j) v.regime
  grows : Tendsto (fun j => (b j).plan.depth) atTop atTop
  onPacket : ∀ j, (w j).OnPacket (books j) (G₁ j) (b j)
  pre : ∀ j, Pre j (w j) (G₁ j) (b j)
  ready : ∀ j i, (b j).plan.threshold ≤ i → s.Ready q j i ∧ Extra j i
  hlifts : (lifts : ℕ) = Module.finrank (Localization.Away r.P.d) (r.P.Cover Bᵣ.ring)
  packet : ∀ j i (hi : (b j).plan.threshold ≤ i),
    MarkedLimits.Accurate a.r q.D (b j).plan.watch i →
    ∀ (P : Packet a.r q.E q.D z.B (OrdinaryLevels.refineOpens q.Xp q.Hl (q.U₀ j)).W
      q.t i (q.w j).w.q), (∀ l : P.Label, MarkedCentres.Centre P l q.Hl) →
      PacketChoices F (w j) (books j) (G₁ j) (b j) hi P (pick j (b j).plan i hi P)
        (levels j (b j).plan i hi P) (top i) (fun ν y t => (hlev j (b j).plan i hi P ν y t).2)
        ξc lifts r₀ (TorusLevels.ruleCharge s.Q).value V₀ (OrdOk j (b j) i hi P)
        (HOk j (b j) i hi P)
  points : ∀ j i, (b j).plan.threshold ≤ i →
    ∀ (P : Packet a.r q.E q.D z.B (OrdinaryLevels.refineOpens q.Xp q.Hl (q.U₀ j)).W
      q.t i (q.w j).w.q) (Ce : ∀ l : P.Label, MarkedCentres.Centre P l q.Hl),
      SeedPoints Ls s.patch s.right s.Y a.r P Ce s.R₀' s.ε s.δ' F.frames (fun _ => 1)
        (fun _ => le_rfl) C₁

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
      grows := D.grows
      common := fun j i hi hw P Ce => (D.packet j i hi hw P Ce).common
      ordinary := fun j i hi hw P Ce => (D.packet j i hi hw P Ce).ordinary
      blocks := fun j i hi hw P Ce => (D.packet j i hi hw P Ce).blocks
      slices := fun j i hi hw P Ce => (D.packet j i hi hw P Ce).slices }
    (fun j i hi hw P Ce => (D.packet j i hi hw P Ce).origin) s.imm D.hlifts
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
`ordinary` (the ordinary banks with their origin and `OrdOk`), `hbanks` (both H banks with
`HOk`, and the slices) and `pair` (the lift pairings of each packet). -/
theorem SeedSite.choices (hF : TorusCharts.Contains q.E s.Q.ground.F)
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
    (ordinary : ∀ j w₀ G₁ (b : PreparedPlan a.r q.E z.B q.t (q.w j) v.regime),
      w₀.OnPacket (books j) G₁ b → Pre j w₀ G₁ b →
      ∀ i (hi : b.plan.threshold ≤ i), MarkedLimits.Accurate a.r q.D b.plan.watch i →
      ∀ (P : Packet a.r q.E q.D z.B (OrdinaryLevels.refineOpens q.Xp q.Hl (q.U₀ j)).W
        q.t i (q.w j).w.q) (_ : ∀ l : P.Label, MarkedCentres.Centre P l q.Hl),
      ∃ delayO : ℕ → ℕ, ∀ delay, delayO ≤ delay → ∀ cost
        (c : b.DirectCommon (SpreadSheets.Base (r.P.fromSpread Bᵣ.ring)) lifts i hi P a.d),
        SeedIssued F w₀ (books j) G₁ b hi P (pick j b.plan i hi P) (levels j b.plan i hi P)
          (top i) (fun ν y t => (hlev j b.plan i hi P ν y t).2) ξc cost delay c →
        Nonempty (Σ o : c.Ordinary, Σ' g : c.Origin o, OrdOk j b i hi P c o g))
    (hbanks : ∀ j w₀ G₁ (b : PreparedPlan a.r q.E z.B q.t (q.w j) v.regime),
      w₀.OnPacket (books j) G₁ b → Pre j w₀ G₁ b →
      ∀ i (hi : b.plan.threshold ≤ i), MarkedLimits.Accurate a.r q.D b.plan.watch i →
      ∀ (P : Packet a.r q.E q.D z.B (OrdinaryLevels.refineOpens q.Xp q.Hl (q.U₀ j)).W
        q.t i (q.w j).w.q) (_ : ∀ l : P.Label, MarkedCentres.Centre P l q.Hl),
      ∃ delayH : ℕ → ℕ, ∀ delay, delayH ≤ delay → ∀ cost
        (c : b.DirectCommon (SpreadSheets.Base (r.P.fromSpread Bᵣ.ring)) lifts i hi P a.d),
        SeedIssued F w₀ (books j) G₁ b hi P (pick j b.plan i hi P) (levels j b.plan i hi P)
          (top i) (fun ν y t => (hlev j b.plan i hi P ν y t).2) ξc cost delay c →
        ∀ o : Σ o : c.Ordinary, c.Origin o,
        ∃ h : c.HBlocks (Division.Slots e.Y e.Y f.π.a) r₀ (TorusLevels.ruleCharge s.Q).value V₀,
          HOk j b i hi P c o.1 h ∧ PreparedPlan.DirectCommon.Slices o.1 h e.g.roof)
    (pair : ∀ j i (P : Packet a.r q.E q.D z.B
        (OrdinaryLevels.refineOpens q.Xp q.Hl (q.U₀ j)).W q.t i (q.w j).w.q)
      (Ce : ∀ l : P.Label, MarkedCentres.Centre P l q.Hl)
      (hdv : ∀ l, IsUnit ((Ce l).g.q (a.r.level i) r.P.d)),
      Nonempty (PacketPairing P Ce hdv)) :
    Nonempty (SeedChoices s books Pre pick top levels hlev ξc lifts r₀ V₀ Extra OrdOk HOk) := by
  obtain ⟨w', G₁, b, grows, hb⟩ := prep (fun j i => s.Ready q j i ∧ Extra j i)
    (fun j => (s.receivers q hF j).and (hextra j))
  have hcom : ∀ j i (hi : (b j).plan.threshold ≤ i)
      (hw : MarkedLimits.Accurate a.r q.D (b j).plan.watch i)
      (P : Packet a.r q.E q.D z.B (OrdinaryLevels.refineOpens q.Xp q.Hl (q.U₀ j)).W
        q.t i (q.w j).w.q) (Ce : ∀ l : P.Label, MarkedCentres.Centre P l q.Hl),
      Nonempty (PacketChoices F (w' j) (books j) (G₁ j) (b j) hi P (pick j (b j).plan i hi P)
        (levels j (b j).plan i hi P) (top i) (fun ν y t => (hlev j (b j).plan i hi P ν y t).2)
        ξc lifts r₀ (TorusLevels.ruleCharge s.Q).value V₀ (OrdOk j (b j) i hi P)
        (HOk j (b j) i hi P)) := by
    intro j i hi hw P Ce
    obtain ⟨dO, hO⟩ := ordinary j (w' j) (G₁ j) (b j) (hb j).1 (hb j).2.1 i hi hw P Ce
    obtain ⟨dH, hH⟩ := hbanks j (w' j) (G₁ j) (b j) (hb j).1 (hb j).2.1 i hi hw P Ce
    obtain ⟨cost, -, hd⟩ := (hb j).1.issued hi P (SpreadSheets.Base (r.P.fromSpread Bᵣ.ring))
      lifts (seedSpreadFrames F (b j) (books j) (pick j (b j).plan i hi P)
        (levels j (b j).plan i hi P) (top i) (fun ν y t => (hlev j (b j).plan i hi P ν y t).2)
        ξc) (pick j (b j).plan i hi P) (fun ν y => seedSpreadFrames_five F _ _ _ _ _ _ _ ν y)
    obtain ⟨c, hc⟩ := hd (dO ⊔ dH)
    obtain ⟨⟨o, g, hg⟩⟩ := hO (dO ⊔ dH) le_sup_left cost c hc
    obtain ⟨h, hh, hs⟩ := hH (dO ⊔ dH) le_sup_right cost c hc ⟨o, g⟩
    exact ⟨{ common := c
             issued := ⟨cost, _, hc⟩
             ordinary := o
             origin := g
             blocks := h
             slices := hs
             ordOk := hg
             hOk := hh }⟩
  have hpts := fun n i hi P Ce =>
    s.seedPoints χ₀ u₀ ((hb n).2.2 i hi).1 P Ce (pair n i P Ce)
  exact ⟨{ w := w', G₁ := G₁, b := b, grows := grows
           onPacket := fun j => (hb j).1
           pre := fun j => (hb j).2.1
           ready := fun j => (hb j).2.2
           hlifts := hlifts
           packet := fun j i hi hw P Ce => Classical.choice (hcom j i hi hw P Ce)
           points := fun n i hi P Ce => Classical.choice (hpts n i hi P Ce) }⟩

end Coverage
end
end SectionConjecture.LogBound.TorusSelection
