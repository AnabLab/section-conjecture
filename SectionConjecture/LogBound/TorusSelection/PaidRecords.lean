import SectionConjecture.LogBound.TorusSelection.OrderedSeats
import SectionConjecture.LogBound.TorusSelection.PlannedRun

/-!
# The ordered seats of a single registered draw

Trchoice 348–425. Read the orders once from the packet, then transport
them to the scale of a schedule. The schedule, the choice of the
receiver and the later successful replica cannot change this family.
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




attribute [local instance] SeedRules.finite
attribute [local instance] Tangent.Edge.current
open PreparedPlan PreparedPlan.DirectCommon
open OrdinaryReceipt

namespace SeedRules

variable (R : SeedRules r C Ls F Menus)
    {q : WorkingAt z} {v : BudgetAt z} (Fp : FramePages.{0}) {tf : ScalarFormats}
    {cert : PriceCert v (SourceTerms.of_frames z Fp 6) tf}
    (m₀ : ModelCert r C Ls F Menus (SeedFrames.bottomProduct F.frames 1).val q)
    (ins : PriceInputs q cert)
    {N : ℕ} {det : Fp.Z → ℕ} (large : ∀ z b, Fp.N z b ≤ N ∧ Fp.bound z b ≤ det z)
    (hmax : ℕ) {hin : R.inputs m₀ ins} (D : R.Draws m₀ ins hin)

set_option maxHeartbeats 400000 in
/-- The records in the packet predicate, on the actual centres and
the proof-relevant packet points of this draw. -/
def Receipts : Prop :=
  ∀ j i hi hw P Ce,
    AtMenu m₀ R.ξc Ce (D.points j i hi P Ce) (D.packet j i hi hw P Ce).origin
      Fp ins large hmax

set_option maxHeartbeats 400000 in
/-- The tail estimate for every packet uses exactly the offsets of its
origin. The actual entries are never inferred from a fitted bank. -/
theorem Receipts.common (h : R.Receipts Fp m₀ ins large hmax D) :
    ∀ j i hi hw P Ce,
      let data := D.packet j i hi hw P Ce
      data.common.CommonOnTail data.origin.actual data.origin.offsets := by
  intro j i hi hw P Ce
  have paid := h j i hi hw P Ce
  unfold AtMenu at paid
  exact paid.common

end SeedRules
end Coverage
end
end SectionConjecture.LogBound.TorusSelection
