import SectionConjecture.LogBound.TorusSelection.PanelRun
import SectionConjecture.LogBound.TorusLevels.IssuedPanel

/-!
# The order book and the actual panels of a stage

Trchoice 348–425, trcal 82–94, trsync 100–176. Extract the plan from
the packet itself, before the matching or the receiver, and use the
orders at the speed selected on the physical sample.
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


open SeedEstimates
attribute [local instance] SeedRules.finite

variable {q : WorkingAt z} {v : BudgetAt z} {st : SourceTerms} {tf : ScalarFormats}
    {cert : PriceCert v st tf}

local notation "cap₀" => JointPlan.Frame.sourceCap u.shape u.band.width a.r.window.lambda₀ z.t₀

namespace SeedRules

variable (R : SeedRules r C Ls F Menus)
    (m : ModelCert r C Ls F Menus (SeedFrames.bottomProduct F.frames 1).val q)
    (ins : PriceInputs q cert)

/-- The entire record admitted by these rules, with the same tops as the
ledger. It contains the proofs of the ordinary and H predicates. -/
abbrev Draws (hin : R.inputs m ins) :=
  SeedChoices m.site ins.books ins.Prepared ins.pick ins.top
    (fun _ _ i _ _ _ _ _ => ins.top i) (fun _ _ i _ _ _ _ _ => ⟨ins.top_pos i, le_rfl⟩)
    R.ξc R.lifts ins.r₀ R.V₀ (R.extra m ins) (R.seatedOk m ins hin) (R.hOk m ins)

variable {hin : R.inputs m ins}

local notation "accuracy₀" => ProductDisks.Book.accuracy (PassiveWindows.allowance (z.δ / 100) cap₀ / 4 / 2)
  (5 * Request.count (2 * f.π.a) a.d)

set_option genInjectivity false in
set_option genSizeOfSpec false in
set_option maxHeartbeats 400000 in
/-- At each admitted packet use its ordinary plan, bank and ticket data
together. The arithmetic scale equality lets the application write the
scale as the square of the selected register's scale. -/
structure PlannedOrders (D : R.Draws m ins hin) where
  packet : ∀ j i hi hw P Ce, ∀ κ : ℝ, κ = (a.r.round.k i : ℝ) →
    (D.packet j i hi hw P Ce).common.CompositePacket (compositeSeeds Ls F ins)
      κ cert.quote.reservation.J accuracy₀
  bank : PLift (∀ j i hi hw P Ce κ hk,
    (D.packet j i hi hw P Ce).origin.actual = (packet j i hi hw P Ce κ hk).entries.actual)
  planned : ∀ j i hi hw P Ce κ hk, (packet j i hi hw P Ce κ hk).entries.Planned

set_option genInjectivity false in
set_option genSizeOfSpec false in
set_option maxHeartbeats 400000 in
/-- Before selecting a schedule, record one plan at the arithmetic scale.
The ordinary producer already has these three fields at the common packet. -/
structure FixedOrders (D : R.Draws m ins hin) where
  packet : ∀ j i hi hw P Ce,
    (D.packet j i hi hw P Ce).common.CompositePacket (compositeSeeds Ls F ins)
      (a.r.round.k i : ℝ) cert.quote.reservation.J accuracy₀
  bank : PLift (∀ j i hi hw P Ce,
    (D.packet j i hi hw P Ce).origin.actual = (packet j i hi hw P Ce).entries.actual)
  planned : ∀ j i hi hw P Ce, (packet j i hi hw P Ce).entries.Planned

variable {R m ins}

set_option maxHeartbeats 400000 in
/-- Write the scale in the form used by the register. Reindex the
entries, the equality with the actual bank and the extension plan
together, so the scale change preserves every occurrence. -/
def FixedOrders.onSchedule {D : R.Draws m ins hin} (fixed : R.FixedOrders m ins D) :
    R.PlannedOrders m ins D where
  packet j i hi hw P Ce κ hk := hk.symm ▸ fixed.packet j i hi hw P Ce
  bank := ⟨fun j i hi hw P Ce κ hk => by
    subst κ
    exact fixed.bank.down j i hi hw P Ce⟩
  planned j i hi hw P Ce κ hk := by
    subst κ
    exact fixed.planned j i hi hw P Ce

set_option maxHeartbeats 400000 in
/-- Keep the seat and receipt comparisons with the very orders selected
by the ordinary producer. The predicate may depend on the centre `Ce`,
the points `D.points j i hi P Ce`, and the actual registered entries.
The equality of scales changes all these data together. -/
theorem fixed_with_seats {D : R.Draws m ins hin}
    (seated : ∀ j i hi hw P Ce (κ : ℝ), κ = (a.r.round.k i : ℝ) →
      (D.packet j i hi hw P Ce).common.CompositePacket (compositeSeeds Ls F ins)
        κ cert.quote.reservation.J accuracy₀ → Prop)
    (registered : ∀ j i hi hw P Ce,
      ∃ reserved, ∃ (x : (D.packet j i hi hw P Ce).common.IssuedEntries
        (a.r.round.k i : ℝ) cert.quote.reservation.J accuracy₀
        F.frames (fun _ _ _ => ins.top i) reserved),
        x.actual = (D.packet j i hi hw P Ce).origin.actual ∧ Nonempty x.Planned ∧
        seated j i hi hw P Ce _ rfl ⟨reserved, x⟩) :
    ∃ fixed : R.FixedOrders m ins D, ∀ j i hi hw P Ce κ hk,
      seated j i hi hw P Ce κ hk (fixed.onSchedule.packet j i hi hw P Ce κ hk) := by
  choose reserved x facts using registered
  let fixed : R.FixedOrders m ins D :=
    ⟨fun j i hi hw P Ce => ⟨reserved j i hi hw P Ce, x j i hi hw P Ce⟩,
      ⟨fun j i hi hw P Ce => (facts j i hi hw P Ce).1.symm⟩,
      fun j i hi hw P Ce => Classical.choice (facts j i hi hw P Ce).2.1⟩
  refine ⟨fixed, ?_⟩
  intro j i hi hw P Ce κ hk
  subst κ
  exact (facts j i hi hw P Ce).2.2

set_option maxHeartbeats 400000 in
/-- The entries and the packets in the registration come from one draw. -/
def PlannedOrders.issue {D : R.Draws m ins hin} (p : R.PlannedOrders m ins D) :
    D.design.orderInputs (compositeSeeds Ls F ins) cert.quote.reservation.J z.δ cap₀ :=
  ⟨p.packet, p.bank.down⟩

set_option maxHeartbeats 400000 in
/-- The geometric input at a registered draw. The chosen receipt pins
the matching, the event and that receiver's list for every packet. -/
def PlannedOrders.reads {D : R.Draws m ins hin} (p : R.PlannedOrders m ins D)
    {A : st.formats.Bounds ins.limits}
    (book : ∀ speed, TourFormats.Orders cert.quote.reservation A ins.limits.tariff speed)
    {N rank : ℕ} (rates : GridInputs.CuspRates N rank) : Prop :=
  ∀ (φ : Rule D.design.issue.1) (x : D.design.issue.1.EventChoices),
    x.Pinned → D.design.issue.2.tests.Holds x →
    (∀ n i hi ha P C,
      let _ := e.g.place.valuation
      (x.lists q.L z.hv e.g.place e.pair le_rfl n i hi ha P C).Realizes
        (φ n i hi ha P C)) →
    D.design.panels (seeds := compositeSeeds Ls F ins) ins book rates p.issue φ

set_option maxHeartbeats 400000 in
/-- Supply the panel at the very book selected before any packet. -/
theorem paid_of_plans {A : st.formats.Bounds ins.limits}
    (book : ∀ speed, TourFormats.Orders cert.quote.reservation A ins.limits.tariff speed)
    {N rank : ℕ} (rates : GridInputs.CuspRates N rank) (cap : A.N ≤ N)
    (orders : ∀ D : R.Draws m ins hin, R.PlannedOrders m ins D)
    (read : ∀ D, (orders D).reads book rates) : R.paid m ins hin := by
  refine ⟨A, book, N, rank, rates, cap, ?_⟩
  exact fun D => ⟨(orders D).issue, read D⟩

end SeedRules
end Coverage
end
end SectionConjecture.LogBound.TorusSelection
