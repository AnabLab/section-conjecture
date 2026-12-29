import SectionConjecture.LogBound.TorusSelection.PlannedRun
import SectionConjecture.LogBound.TorusLevels.GuardedLayer

/-!
# Both guarded tests on the selected orders

Trsync 100–176 and trcal 114–189. Keep the edge bound at the
common amplitude. Both tests and all of their lower modes are run
at the selected physical measurement before weakening the test for
the panel conclusion.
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

section
variable {seeds : CompositeSeeds}

set_option maxHeartbeats 400000 in
/-- Test the requested scalar grid and the marked orders at a common
amplitude on this design, with the order and reservation fixed. -/
def RegisteredDesign.guardedPanels (d : RegisteredDesign q v)
    (ins : PriceInputs q cert) {A : st.formats.Bounds ins.limits}
    (book : ∀ speed, TourFormats.Orders cert.quote.reservation A ins.limits.tariff speed)
    {N rank : ℕ} (rates : GridInputs.CuspRates N rank) :
    d.orderInputs seeds cert.quote.reservation.J z.δ cap₀ → Rule d.issue.1 → Prop := by
  cases d
  rename_i design origin hopen hlifts ledger
  exact fun issue φ => PriceSequence.GuardedExperiment design origin φ cert.bills issue book rates
    (e.gateSystems u.W a.d a.R₀) u.band.width a.R₀ z.t₀ a.ha

set_option maxHeartbeats 400000 in
/-- The edge condition is paid for by strengthening the common mode test. -/
theorem RegisteredDesign.panels_of_guarded (d : RegisteredDesign q v)
    (ins : PriceInputs q cert) {A : st.formats.Bounds ins.limits}
    (book : ∀ speed, TourFormats.Orders cert.quote.reservation A ins.limits.tariff speed)
    {N rank : ℕ} (rates : GridInputs.CuspRates N rank)
    (issue : d.orderInputs seeds cert.quote.reservation.J z.δ cap₀) (φ : Rule d.issue.1)
    (g : d.guardedPanels (seeds := seeds) ins book rates issue φ) :
    d.panels (seeds := seeds) ins book rates issue φ := by
  cases d
  rename_i design origin hopen hlifts ledger
  exact PriceSequence.GuardedExperiment.panels design origin φ cert.bills issue book rates g

end

namespace SeedRules

variable (R : SeedRules r C Ls F Menus)
    (m : ModelCert r C Ls F Menus (SeedFrames.bottomProduct F.frames 1).val q)
    (ins : PriceInputs q cert)

variable {R m ins} {hin : R.inputs m ins}

set_option maxHeartbeats 400000 in
/-- The geometric input at a registered draw. The chosen receipt pins
the matching, the event and that receiver's list for every packet. -/
def PlannedOrders.guarded {D : R.Draws m ins hin} (orderBook : R.PlannedOrders m ins D)
    {A : st.formats.Bounds ins.limits}
    (book : ∀ speed, TourFormats.Orders cert.quote.reservation A ins.limits.tariff speed)
    {N rank : ℕ} (rates : GridInputs.CuspRates N rank) : Prop :=
  ∀ (φ : Rule D.design.issue.1) (x : D.design.issue.1.EventChoices),
    x.Pinned → D.design.issue.2.tests.Holds x →
    (∀ n i hi ha P C,
      let _ := e.g.place.valuation
      (x.lists q.L z.hv e.g.place e.pair le_rfl n i hi ha P C).Realizes
        (φ n i hi ha P C)) →
    D.design.guardedPanels (seeds := compositeSeeds Ls F ins) ins book rates orderBook.issue φ

set_option maxHeartbeats 400000 in
/-- Once the prescribed comparison has been checked, discard the extra
common edge test to feed the panel theorem. -/
theorem PlannedOrders.reads_of_guarded {D : R.Draws m ins hin} (orderBook : R.PlannedOrders m ins D)
    {A : st.formats.Bounds ins.limits}
    (book : ∀ speed, TourFormats.Orders cert.quote.reservation A ins.limits.tariff speed)
    {N rank : ℕ} (rates : GridInputs.CuspRates N rank)
    (g : orderBook.guarded book rates) : orderBook.reads book rates := by
  intro φ x pin held realizes
  exact D.design.panels_of_guarded (seeds := compositeSeeds Ls F ins) ins book rates orderBook.issue φ
    (g φ x pin held realizes)

end SeedRules
end Coverage
end
end SectionConjecture.LogBound.TorusSelection
