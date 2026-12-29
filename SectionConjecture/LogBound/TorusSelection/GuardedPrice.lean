import SectionConjecture.LogBound.TorusSelection.GuardedOrders
import SectionConjecture.LogBound.TorusSelection.PhysicalPrice

/-!
# The guarded experiment at the selected book

Trchoice 348–425 and trsync 100–176. Both comparisons on the measured
orders use the selected quote. Only the scalar edge bound is discarded
when we pass to the payment required for the rules.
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

namespace SeedRules

open ModelCert TourFormats

variable (R : SeedRules r C Ls F Menus)
    (M : ModelCert r C Ls F Menus (SeedFrames.bottomProduct F.frames 1).val q)
    (menu : PriceMenu q) (floor : menu.scalar.Z → ℝ) (probe : ℕ)
    (test : OrdinaryReceipt.PhysicalTest menu floor probe R.lifts M v)

set_option maxHeartbeats 400000 in
/-- The readings needed at the supplied price. Both equalities are
retained when the original abstract price is unpacked into its two lists.
For each draw the readings must hold on the orders carrying its receipts. -/
def GuardedReadings (count : ℕ) (ins : PriceInputs q cert) : Prop :=
  ∀ (c : PriceCert v (SourceTerms.of_frames z menu.frames 6) menu.scalar)
    (clock : ClockBound (F := F) c (M.atBoth menu v count (M.commonCoeff menu)).list) (T₀ : ℕ → ℝ),
    let A := M.onProduct c (M.atBoth menu v count (M.commonCoeff menu)).list menu.depth clock M.seed_discs.choose M.seed_discs.choose_spec.1
    let d := M.listed A c T₀
    HEq cert c → HEq ins d →
    ∀ (funded : menu.Funded floor probe d),
      (∀ j, (M.atBoth menu v count (M.commonCoeff menu)).list.lower j ≤ T₀ j) →
      M.PaidPool c A menu.depth d →
      ∀ hin : R.inputs M d,
        ∀ (D : R.Draws M d hin) (orders : R.FixedOrders M d D),
          R.KeepsPhysical test funded D orders →
            orders.onSchedule.guarded funded.reserve.book funded.reserve.rates

set_option maxHeartbeats 400000 in
/-- Unpack both price lists, then fix the entries under that receipt.
The guarded test is needed only on the orders of this draw. -/
theorem paid_of_guarded (ins : PriceInputs q cert) (hin : R.inputs M ins)
    (record : ∀ {c : PriceCert v (SourceTerms.of_frames z menu.frames 6) menu.scalar}
      (d : PriceInputs q c), R.inputs M d →
      R.ordOk M d = OrdinaryReceipt.backedSeat menu floor probe R.ξc R.lifts M test d)
    (priced : M.PricedMenu menu floor probe ins)
    (read : R.GuardedReadings M menu floor probe test cert.quote.reservation.count ins) : R.paid M ins hin := by
  apply R.paid_at_price M menu floor probe test ins hin record priced
  intro c clock T₀ A d hc hd funded large paid ok D ord keeps
  exact ord.onSchedule.reads_of_guarded funded.reserve.book funded.reserve.rates
    (read c clock T₀ hc hd funded large paid ok D ord keeps)

end SeedRules
end Coverage
end
end SectionConjecture.LogBound.TorusSelection
