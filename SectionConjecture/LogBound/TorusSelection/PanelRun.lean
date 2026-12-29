import SectionConjecture.LogBound.TorusSelection.MakeDesign
import SectionConjecture.LogBound.TorusLevels.DailyPanel

/-!
# Run the experiment on the registered seed design

Part of #2920. The two invoices and the bounds are the ones of the
approved price inputs. Choose the full family of orders and rates once,
before selecting the seed design, receivers or physical observations.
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


/-- The composite frames of the selected order and its actual ledger levels.
`SeedChoices.design` assigns `ins.top i` to every factor at i. -/
def compositeSeeds (Ls : SeedLines r) (F : Ls.Frames Λ) (ins : PriceInputs q cert) :
    CompositeSeeds where
  Sd := _
  hall t := (Ls.line t).cage.W
  frames := F.frames
  top := ins.top

set_option maxHeartbeats 400000 in
/-- Issue the orders on this design before choosing a receiver. -/
def RegisteredDesign.orderInputs (d : RegisteredDesign q v)
    (seeds : CompositeSeeds) (J δ Bc : ℝ) : Type 1 := by
  cases d
  rename_i design origin hopen hlifts ledger
  exact PriceSequence.CompositeIssue design origin seeds J δ Bc

variable {seeds : CompositeSeeds}
local notation "cap₀" => JointPlan.Frame.sourceCap u.shape u.band.width a.r.window.lambda₀ z.t₀

set_option maxHeartbeats 400000 in
/-- The orders of this design use its own origins. The systems and their
invoice were fixed for this stage before choosing the physical readings. -/
def RegisteredDesign.panels (d : RegisteredDesign q v)
    (ins : PriceInputs q cert) {A : st.formats.Bounds ins.limits}
    (book : ∀ speed, TourFormats.Orders cert.quote.reservation A ins.limits.tariff speed)
    {N rank : ℕ} (rates : GridInputs.CuspRates N rank) :
    d.orderInputs seeds cert.quote.reservation.J z.δ cap₀ → Rule d.issue.1 → Prop := by
  cases d
  rename_i design origin hopen hlifts ledger
  exact fun issue φ => PriceSequence.PanelExperiment design origin φ cert.bills issue book rates
    (e.gateSystems u.W a.d a.R₀) u.band.width a.R₀ z.t₀ a.ha

set_option maxHeartbeats 400000 in
/-- Use the quoted source cap at both payments, on the actual register. -/
theorem RegisteredDesign.trials_of_panels (d : RegisteredDesign q v)
    (ins : PriceInputs q cert) {A : st.formats.Bounds ins.limits}
    (book : ∀ speed, TourFormats.Orders cert.quote.reservation A ins.limits.tariff speed)
    {N rank : ℕ} (rates : GridInputs.CuspRates N rank)
    (cap : A.N ≤ N) (issue : d.orderInputs seeds cert.quote.reservation.J z.δ cap₀)
    (φ : Rule d.issue.1)
    (paid : d.panels (seeds := seeds) ins book rates issue φ) : Trials d.issue.1 φ := by
  apply PriceSequence.PaidExperiment.same _ _ book cert.bills rates cap
  have hcap : v.Bc = JointPlan.Frame.sourceCap u.shape u.band.width
      a.r.window.lambda₀ z.t₀ := congrArg BudgetAt.Bc cert.quote.exact_budget
  rw [hcap]
  cases d
  rename_i design origin hopen hlifts ledger
  exact PriceSequence.PanelExperiment.paid design origin φ cert.bills issue book rates
    cert.quote.exponents paid

/-- The receiver uses the issued registration, including its pinned
choices. Both readiness tests are inside the single paid experiment. -/
def RegisteredDesign.usesOrders (d : RegisteredDesign q v) (seeds : CompositeSeeds)
    (ins : PriceInputs q cert) {A : st.formats.Bounds ins.limits}
    (book : ∀ speed, TourFormats.Orders cert.quote.reservation A ins.limits.tariff speed)
    {N rank : ℕ} (rates : GridInputs.CuspRates N rank) : Prop :=
    ∃ issue : d.orderInputs seeds cert.quote.reservation.J z.δ cap₀,
    ∀ (φ : Rule d.issue.1) (x : d.issue.1.EventChoices),
      x.Pinned → d.issue.2.tests.Holds x →
      (∀ n i hi ha P C,
        let _ := e.g.place.valuation
        (x.lists q.L z.hv e.g.place e.pair le_rfl n i hi ha P C).Realizes
          (φ n i hi ha P C)) →
      d.panels (seeds := seeds) ins book rates issue φ

/-- The same book is used for every family of packets built by these
rules from the specified admitted inputs (the ordinary record is read at the seat, with the
witness `hin` of admission). -/
def SeedRules.paid (R : SeedRules r C Ls F Menus)
    (m : ModelCert r C Ls F Menus (SeedFrames.bottomProduct F.frames 1).val q)
    (ins : PriceInputs q cert) (hin : R.inputs m ins) : Prop :=
  ∃ (A : st.formats.Bounds ins.limits)
      (book : ∀ speed, TourFormats.Orders cert.quote.reservation A ins.limits.tariff speed)
      (N rank : ℕ) (rates : GridInputs.CuspRates N rank),
    A.N ≤ N ∧
    ∀ D : SeedChoices m.site ins.books ins.Prepared ins.pick ins.top
      (fun _ _ i _ _ _ _ _ => ins.top i) (fun _ _ i _ _ _ _ _ => ⟨ins.top_pos i, le_rfl⟩)
      R.ξc R.lifts ins.r₀ R.V₀ (R.extra m ins) (R.seatedOk m ins hin) (R.hOk m ins),
      D.design.usesOrders (compositeSeeds Ls F ins) ins book rates

set_option maxHeartbeats 400000 in
/-- The run input of the registered experiment, on exactly the
witness supplied by the accepted seed design. -/
theorem SeedRules.trials (R : SeedRules r C Ls F Menus)
    (supply : ∀ (m : ModelCert r C Ls F Menus (SeedFrames.bottomProduct F.frames 1).val q)
      {st : SourceTerms} {tf : ScalarFormats} {cert : PriceCert v st tf}
      (ins : PriceInputs q cert) (hin : R.inputs m ins), R.paid m ins hin)
    (d : RegisteredDesign q v) (ok : seedOk R d)
    (φ : Rule d.issue.1) (x : d.issue.1.EventChoices)
    (pin : x.Pinned) (tests : d.issue.2.tests.Holds x)
    (realizes : ∀ n i hi ha P C,
      let _ := e.g.place.valuation
      (x.lists q.L z.hv e.g.place e.pair le_rfl n i hi ha P C).Realizes
        (φ n i hi ha P C)) : Trials d.issue.1 φ := by
  obtain ⟨m, st, tf, cert, ins, hin, D, rfl⟩ := ok
  obtain ⟨A, book, N, rank, rates, cap, use⟩ := supply m ins hin
  obtain ⟨issue, read⟩ := use D
  exact D.design.trials_of_panels (seeds := compositeSeeds Ls F ins) ins book rates cap issue φ
    (read φ x pin tests realizes)

end Coverage
end
end SectionConjecture.LogBound.TorusSelection
