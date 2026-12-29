import SectionConjecture.LogBound.TorusSelection.SeatPredicate

/-!
# The physical occurrence under the same ordinary receipt

The predicate of the stage is applied to the actual packet, including
its original entries and all extensions, at the given number of marks.
Both the preparation and its comparison with the quote occur before the
draw. Trchoice 348–425 and trmark 370–395.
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

local notation "cap₀" => JointPlan.Frame.sourceCap u.shape u.band.width a.r.window.lambda₀ z.t₀
local notation "acc₀" => ProductDisks.Book.accuracy
  (PassiveWindows.allowance (z.δ / 100) cap₀ / 4 / 2) (5 * Request.count (2 * f.π.a) a.d)

set_option maxHeartbeats 400000 in
/-- The geometrical and numerical comparisons for the actual occurrences.
This predicate can inspect the selected frames, schedule, representatives
and coefficient bounds of the given packet at the original ordinals. -/
abbrev PhysicalTest (v : BudgetAt z) :=
  ∀ {c : PriceCert v (SourceTerms.of_frames z menu.frames 6) menu.scalar}
    (d : PriceInputs q c), menu.Funded floor probe d →
  ∀ {j i : ℕ} {b : PreparedPlan a.r q.E z.B q.t (q.w j) v.regime}
    {hi : b.plan.threshold ≤ i}
    {P : Packet a.r q.E q.D z.B (OrdinaryLevels.refineOpens q.Xp q.Hl (q.U₀ j)).W
      q.t i (q.w j).w.q}
    (Ce : ∀ l : P.Label, MarkedCentres.Centre P l q.Hl),
    SeedPoints Ls m₀.site.patch m₀.site.right m₀.site.Y a.r P Ce m₀.site.R₀'
      m₀.site.ε m₀.site.δ' F.frames (fun _ => 1) (fun _ => le_rfl)
      (SeedFrames.bottomProduct F.frames 1).val →
  ∀ (dc : b.DirectCommon (SpreadSheets.Base (r.P.fromSpread Bᵣ.ring)) lifts i hi P a.d) (w : ℕ),
    dc.CompositePacket (compositeSeeds Ls F d) ((w ^ 2 : ℕ) : ℝ)
      c.quote.reservation.J acc₀ → Prop

variable (test : PhysicalTest menu floor probe lifts m₀ v)

set_option maxHeartbeats 400000 in
/-- The actual book of each retained order satisfies the stage test. -/
def backedSeat {st : SourceTerms} {tf : ScalarFormats} {c : PriceCert v st tf}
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
      ∃ w : ℕ, ∃ u : dc.CompositePacket (compositeSeeds Ls F d') ((w ^ 2 : ℕ) : ℝ)
          c'.quote.reservation.J acc₀,
        u.entries.actual = g.actual ∧ dc.CommonOnTail g.actual g.offsets ∧
        WithBills m₀ d' ξc seat.Ce seat.pts menu.frames c'.quote.reservation
          (fun ν y _ _ _ => (d'.pick j b.plan i hi P ν y).1.1) h.large h.holeBound
          u.entries c'.bills (fun ν y => (d'.pick j b.plan i hi P ν y).1.2) ∧
        test d' h seat.Ce seat.pts dc w u

set_option maxHeartbeats 400000 in
/-- Retain the record of this packet when forgetting the stage condition. -/
theorem backedSeat.atSeat {st : SourceTerms} {tf : ScalarFormats} {c : PriceCert v st tf}
    (d : PriceInputs q c) (j : ℕ) (b : PreparedPlan a.r q.E z.B q.t (q.w j) v.regime)
    (i : ℕ) (hi : b.plan.threshold ≤ i)
    (P : Packet a.r q.E q.D z.B (OrdinaryLevels.refineOpens q.Xp q.Hl (q.U₀ j)).W
      q.t i (q.w j).w.q)
    (seat : OrdinarySeat m₀.site st P)
    (dc : b.DirectCommon (SpreadSheets.Base (r.P.fromSpread Bᵣ.ring)) lifts i hi P a.d)
    (o : dc.Ordinary) (g : dc.Origin o)
    (h : backedSeat menu floor probe ξc lifts m₀ test d j b i hi P seat dc o g) :
    atSeat menu floor probe ξc lifts m₀ d j b i hi P seat dc o g := by
  obtain ⟨pages, c', d', hc, hd, fund, w, u, actual, common, bills, _⟩ := h
  exact ⟨pages, c', d', hc, hd, fund, w, u.reserved, u.entries, actual, common, bills⟩

variable {menu floor probe ξc lifts m₀ test}

section issue

variable {cert : PriceCert v (SourceTerms.of_frames z menu.frames 6) menu.scalar}
    (ins : PriceInputs q cert) (funded : menu.Funded floor probe ins)

set_option maxHeartbeats 400000 in
/-- The issued entries of `IssuedOrdinary` on one packet, carried by a
composite packet `u` on which the stage test holds. The test reads the
same entries as the bills and the day rates. -/
def IssuedBacked {j i : ℕ} {pl : PreparedPlan a.r q.E z.B q.t (q.w j) v.regime}
    {hi : pl.plan.threshold ≤ i}
    {P : Packet a.r q.E q.D z.B (OrdinaryLevels.refineOpens q.Xp q.Hl (q.U₀ j)).W
      q.t i (q.w j).w.q}
    (Ce : ∀ l : P.Label, MarkedCentres.Centre P l q.Hl)
    (pts : SeedPoints Ls m₀.site.patch m₀.site.right m₀.site.Y a.r P Ce m₀.site.R₀'
      m₀.site.ε m₀.site.δ' F.frames (fun _ => 1) (fun _ => le_rfl)
      (SeedFrames.bottomProduct F.frames 1).val)
    (dc : pl.DirectCommon (SpreadSheets.Base (r.P.fromSpread Bᵣ.ring)) lifts i hi P a.d) :
    Prop :=
  ∃ (w : ℕ) (u : dc.CompositePacket (compositeSeeds Ls F ins) ((w ^ 2 : ℕ) : ℝ)
      cert.quote.reservation.J acc₀),
    WithBills m₀ ins ξc Ce pts menu.frames cert.quote.reservation
      (fun ν y _ _ _ => (ins.pick j pl.plan i hi P ν y).1.1) funded.large funded.holeBound
      u.entries cert.bills (fun ν y => (ins.pick j pl.plan i hi P ν y).1.2) ∧
    test ins funded Ce pts dc w u ∧
    ∃ offsets : ℕ → Request (2 * f.π.a) a.d → pl.plan.Active →
      LogBound.Test → P.Label → ℝ × ℝ,
      (∀ j₀ ν y τ lab, 0 ≤ (offsets j₀ ν y τ lab).1 ∧ 0 ≤ (offsets j₀ ν y τ lab).2) ∧
      ∀ j₀ ν y τ (hτ : τ ≠ LogBound.Test.H) (lab : P.Label), ∀ᶠ n in atTop,
        ∀ hn : dc.counts.start j₀ ≤ n,
          Nonempty (DayRates (u.entries.ext n j₀ hn ν y τ hτ lab) (OperandPairs.orders hn y)
            pl.plan.env.F (commonHeight (q.w j).w P) y.1.exponent dc.cost.growth
            (offsets j₀ ν y τ lab).1 (offsets j₀ ν y τ lab).2)

set_option maxHeartbeats 400000 in
/-- `IssueOnPackets` with the stage test: at every admitted packet, one
delay precedes all four tests, and every issued common packet has entries
passing the test. -/
def IssueBacked (extra : ℕ → ℕ → Prop) : Prop :=
  ∀ j w₀ G₁ (b : PreparedPlan a.r q.E z.B q.t (q.w j) v.regime),
    w₀.OnPacket (ins.books j) G₁ b → ins.Prepared j w₀ G₁ b →
    ∀ i (hi : b.plan.threshold ≤ i), m₀.site.Ready q j i ∧ extra j i →
    MarkedLimits.Accurate a.r q.D b.plan.watch i →
    ∀ (P : Packet a.r q.E q.D z.B (OrdinaryLevels.refineOpens q.Xp q.Hl (q.U₀ j)).W
      q.t i (q.w j).w.q) (Ce : ∀ l : P.Label, MarkedCentres.Centre P l q.Hl)
      (pts : SeedPoints Ls m₀.site.patch m₀.site.right m₀.site.Y a.r P Ce m₀.site.R₀'
        m₀.site.ε m₀.site.δ' F.frames (fun _ => 1) (fun _ => le_rfl)
        (SeedFrames.bottomProduct F.frames 1).val),
    ∃ delayO : ℕ → ℕ, ∀ delay, delayO ≤ delay → ∀ cost
      (c : b.DirectCommon (SpreadSheets.Base (r.P.fromSpread Bᵣ.ring)) lifts i hi P a.d),
      SeedIssued F w₀ (ins.books j) G₁ b hi P (ins.pick j b.plan i hi P)
        (fun _ _ _ => ins.top i) (ins.top i) (fun _ _ _ => le_rfl) ξc cost delay c →
      IssuedBacked (test := test) ins funded Ce pts c

set_option maxHeartbeats 400000 in
/-- The ordinary banks of the backed rule at a funded menu. The origin is
installed from the entries of the composite packet and their offsets. -/
theorem banks_backed (extra : ℕ → ℕ → Prop)
    (h : IssueBacked (test := test) ins funded extra) :
    OrdinaryBanks m₀.site ins.books ins.Prepared ins.pick ins.top
      (fun _ _ i _ _ _ _ _ => ins.top i) (fun _ _ i _ _ _ _ _ => ⟨ins.top_pos i, le_rfl⟩)
      ξc lifts extra
      (fun j b i hi P Ce pts => backedSeat menu floor probe ξc lifts m₀ test ins j b i hi P
        ⟨menu.frames, ⟨rfl⟩, Ce, pts⟩) := by
  intro j w₀ G₁ b packet prepared i hi stage acc P Ce pts
  obtain ⟨delayO, valid⟩ := h j w₀ G₁ b packet prepared i hi stage acc P Ce pts
  refine ⟨delayO, fun delay le cost c issued => ?_⟩
  obtain ⟨w, u, bills, tested, offsets, nonneg, prices⟩ := valid delay le cost c issued
  exact ⟨c.ordinaryOf u.entries.actual offsets nonneg,
    ⟨u.entries.actual, offsets, nonneg, rfl⟩, rfl, cert, ins, HEq.rfl, HEq.rfl, funded, w, u,
    rfl, commonOnTail_of_entries u.entries offsets prices, bills, tested⟩

end issue

variable (m₀) in
/-- Both lists are priced on the moving terms of the menu. -/
theorem terms_of_both {st : SourceTerms} {tf : ScalarFormats} {cert : PriceCert v st tf}
    {ins : PriceInputs q cert} (both : m₀.BothLists menu floor probe ins) :
    st = SourceTerms.of_frames z menu.frames 6 := by
  cases both
  rfl

/-- The reservation in `BothLists` funds the menu at the same input. -/
theorem funded_of_both {st : SourceTerms} {tf : ScalarFormats} {cert : PriceCert v st tf}
    {ins : PriceInputs q cert} (both : m₀.BothLists menu floor probe ins) :
    ∃ (c' : PriceCert v (SourceTerms.of_frames z menu.frames 6) menu.scalar)
      (d' : PriceInputs q c'), HEq cert c' ∧ HEq ins d' ∧ menu.Funded floor probe d' := by
  cases both with
  | book c clock T₀ paid large ranks width covered =>
    exact ⟨c, _, HEq.rfl, HEq.rfl, paid, ranks, width⟩

set_option maxHeartbeats 400000 in
/-- The ordinary banks of the backed rule at an input with both lists.
`Adm` is any condition on price inputs that holds at `ins`; the issued
entries are needed only at the inputs satisfying it, with the funding
chosen there. -/
theorem banks_of_both
    (Adm : ∀ {st : SourceTerms} {tf : ScalarFormats} {cert : PriceCert v st tf},
      PriceInputs q cert → Prop)
    {st : SourceTerms} {tf : ScalarFormats} {cert : PriceCert v st tf}
    {ins : PriceInputs q cert} (both : m₀.BothLists menu floor probe ins) (adm : Adm ins)
    (issue : ∀ {cert' : PriceCert v (SourceTerms.of_frames z menu.frames 6) menu.scalar}
      (ins' : PriceInputs q cert'), Adm ins' → ∀ funded : menu.Funded floor probe ins',
      ∃ limit : ℕ → ℕ, ∀ extra : ℕ → ℕ → Prop, (∀ j i, extra j i → limit j ≤ i) →
        IssueBacked (test := test) ins' funded extra) :
    ∃ limit : ℕ → ℕ, ∀ extra : ℕ → ℕ → Prop, (∀ j i, extra j i → limit j ≤ i) →
      OrdinaryBanks m₀.site ins.books ins.Prepared ins.pick ins.top
        (fun _ _ i _ _ _ _ _ => ins.top i) (fun _ _ i _ _ _ _ _ => ⟨ins.top_pos i, le_rfl⟩)
        ξc lifts extra
        (fun j b i hi P Ce pts => backedSeat menu floor probe ξc lifts m₀ test ins j b i hi P
          ⟨menu.frames, ⟨terms_of_both m₀ both⟩, Ce, pts⟩) := by
  cases both with
  | book c clock T₀ paid large ranks width covered =>
    have funded : menu.Funded floor probe _ := ⟨paid, ranks, width⟩
    obtain ⟨limit, hlimit⟩ := issue _ adm funded
    exact ⟨limit, fun extra hextra => banks_backed _ funded extra (hlimit extra hextra)⟩

/-- An input priced by the menu is on the moving terms of the menu. -/
theorem _root_.SectionConjecture.LogBound.TorusSelection.Coverage.ModelCert.PricedMenu.terms
    {st : SourceTerms} {tf : ScalarFormats} {cert : PriceCert v st tf}
    {ins : PriceInputs q cert} (h : m₀.PricedMenu menu floor probe ins) :
    st = SourceTerms.of_frames z menu.frames 6 :=
  terms_of_both m₀ (menu := m₀.atBoth menu v cert.quote.reservation.count (m₀.commonCoeff menu)) h

/-- An input priced by the menu has a funding of the menu at that input. -/
theorem _root_.SectionConjecture.LogBound.TorusSelection.Coverage.ModelCert.PricedMenu.funded
    {st : SourceTerms} {tf : ScalarFormats} {cert : PriceCert v st tf}
    {ins : PriceInputs q cert} (h : m₀.PricedMenu menu floor probe ins) :
    ∃ (c' : PriceCert v (SourceTerms.of_frames z menu.frames 6) menu.scalar)
      (d' : PriceInputs q c'), HEq cert c' ∧ HEq ins d' ∧ menu.Funded floor probe d' :=
  funded_of_both (menu := m₀.atBoth menu v cert.quote.reservation.count (m₀.commonCoeff menu)) h

set_option maxHeartbeats 400000 in
/-- The ordinary banks of the backed rule at an input priced by the menu,
from the issued entries at the admitted inputs. -/
theorem banks_of_priced
    (Adm : ∀ {st : SourceTerms} {tf : ScalarFormats} {cert : PriceCert v st tf},
      PriceInputs q cert → Prop)
    {st : SourceTerms} {tf : ScalarFormats} {cert : PriceCert v st tf}
    {ins : PriceInputs q cert} (priced : m₀.PricedMenu menu floor probe ins) (adm : Adm ins)
    (issue : ∀ {cert' : PriceCert v (SourceTerms.of_frames z menu.frames 6) menu.scalar}
      (ins' : PriceInputs q cert'), Adm ins' → ∀ funded : menu.Funded floor probe ins',
      ∃ limit : ℕ → ℕ, ∀ extra : ℕ → ℕ → Prop, (∀ j i, extra j i → limit j ≤ i) →
        IssueBacked (test := test) ins' funded extra) :
    ∃ limit : ℕ → ℕ, ∀ extra : ℕ → ℕ → Prop, (∀ j i, extra j i → limit j ≤ i) →
      OrdinaryBanks m₀.site ins.books ins.Prepared ins.pick ins.top
        (fun _ _ i _ _ _ _ _ => ins.top i) (fun _ _ i _ _ _ _ _ => ⟨ins.top_pos i, le_rfl⟩)
        ξc lifts extra
        (fun j b i hi P Ce pts => backedSeat menu floor probe ξc lifts m₀ test ins j b i hi P
          ⟨menu.frames, ⟨priced.terms⟩, Ce, pts⟩) :=
  banks_of_both (menu := m₀.atBoth menu v cert.quote.reservation.count (m₀.commonCoeff menu))
    (test := test) Adm priced adm issue

end OrdinaryReceipt
end Coverage
end
end SectionConjecture.LogBound.TorusSelection
