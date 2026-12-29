import SectionConjecture.LogBound.TorusSelection.StageColumns
import SectionConjecture.LogBound.TorusSelection.AtDisplay
import SectionConjecture.LogBound.TorusSelection.SeedBounds
import SectionConjecture.LogBound.TorusSelection.StageOrder

/-!
# The menu of the actual marked order

Trmark 45–62, 95–119 and 188–211. Use the plan selected for the
stage and the stops displayed on its common centre. A single desk
supplies both selections. The original arithmetic marking pays for
the entire family of references before the levels are issued.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusSelection.Coverage

open SAV AV Vertical TorusCharts TorusCharts.Centre MarkedCharts MvPolynomial GenericData
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds
open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open SeedEstimates.CircleSeed.GeometricTree

attribute [local instance] Counterexample.Coordinates.completedAlgebra

noncomputable section

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {X : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {c₀ : Counterexample G X m y} {c : c₀.Coordinates} {o : c₀.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {l : o.Charts f.π.toProjector}
  {U : ScalarOpen l.φ.W.family}
  {K : Type} [Field K]
  [Algebra (MvPolynomial (Fin f.π.a) U.C.R) K]
  {σ : k →+* ℂ}

variable [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] [CharZero K]
  [IsFractionRing (MvPolynomial (Fin f.π.a) U.C.R) K]
  [Tangent.Current] {Kd : IntermediateField ℚ ℂ}
  [Algebra K ℂ] {D : Desk Kd} {Nd : Ordinary.Generators (SeedBridge.initialDesk D)}
  {Bt : Ordinary.Tests Nd} {e : Setup l} {ε : ℝ}

open SeedBridge SeedEstimates.CircleSeed.GeometricTree.Ordinary PeriodFlags


variable {src : MarkedSource D (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim)}

variable {closed : src.Closed} {a : StageAt e} {n : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim)}

namespace StageOrder

variable (w : StageOrder (U := U) (K := K) σ ε Bt src closed a n)

open TorusLevels OAI.NumberTheory.Transcendence.Groups
open SeedEstimates RootedSweep
open scoped Classical

/-- The actual last vertices of the displayed composites, indexed by
the codes of the single plan of this order. -/
abbrev stops : StopFamily (fun _ : Unit => w.display.s) :=
  columnFamily (e := e) (U := U) (K := K) (σ := σ) (ε := ε) (n := n) (ts := {w.x})
    (fun _ : Unit => w.display.s) w.table

variable [Algebra f.π.F ℂ]

open TorusExpansion TorusSamples PeriodBoxes
open TraceCharts Projection.Geometry AlgebraicGeometry
open InverseChart LocalSplitting.Receiver Pullback Vertical.Family

attribute [local instance] PairPatch.ring PairPatch.alg Requirements.fin

variable {nᵣ Nᵣ : ℕ} {Vᵣ : Universal (Projection.Geometry.target f.π.toProjector) nᵣ}
  {Uᵣ : ScalarOpen Vᵣ.family}
  {Kᵣ Lᵣ : Type} [Field Kᵣ] [Field Lᵣ] [Algebra (MvPolynomial (Fin nᵣ) Uᵣ.C.R) Kᵣ]
  [Algebra Kᵣ Lᵣ] {Bᵣ : TorusCharts.Centre Uᵣ Nᵣ Kᵣ Lᵣ}
  {ϑ : Type} {Jᵣ Iᵣ Hᵣ : ϑ → Type} {Dᵣ : ∀ t, Bᵣ.Paths (Jᵣ t) (Iᵣ t) (Hᵣ t)}
  {σᵣ : k →+* ℂ} {sᵣ : Vᵣ.family.Normalized l.T} {ιᵣ : Type} {zᵣ : ιᵣ → l.T.R}
  {Λ : Type}
  {r : (Centre.Paths.jointPaths Dᵣ).OnCover sᵣ zᵣ σᵣ} {C : ArcChart l (fun g : e.Y => g.val)}
  {Ls : SeedLines r} {F : Ls.Frames Λ} {Menus : SeedMenus (e := e) r} {C₀ : ℕ}
  {a₁ : StageAt e} {u : RegisterAt a₁} {z : LocalAt u}

open CostedLists SeedEstimates PricePlan PriceChange
open TourFormats.ScalarBills MarkedDraws JointPlan.Centres OperandLetters
attribute [local instance] ListTerms.finite ListTerms.tails

variable [Fintype ϑ] {q : WorkingAt z}

open OAI.AlgebraicGeometry.ZilberPink Schanuel Presentation CAT Circuit
open HodgeBounds Transport PeriodCalibration ArchSlice Wire.Letters
open TourFormats CircleSeed OrdinaryTree RootedSweep Construction
open scoped Grid Alphabet

open MarkedSystems PuiseuxBounds MarkedCharts Arith
open AffinePackets.Graph.Extensions TorusExpansion.Interpolation
open MovingGates VolumeComparison Puiseux Adapter
attribute [local instance] JointPlan.Centres.fibreFintype

variable (M : ModelCert r C Ls F Menus C₀ q) (bounds : ScheduleBounds) (loss : ℕ)

set_option maxHeartbeats 400000 in
/-- Use the sector's actual columns on both sides and reserve the
maximum reference loss along with the order of the original schedule. -/
def menuAt : SeedMenu q :=
  M.displayedMenu (Z := Unit) (p₀ := fun _ => w.display.plan)
    {bounds with order := max loss bounds.order} (fun _ => ((), ()))
    (fun _ => w.display.prepared.cols) w.stops

set_option maxHeartbeats 400000 in
/-- The dyadic precision in the price list covers every reference
for which the joint reading reserved `loss` extra levels. -/
theorem menuAt_loss :
    loss ≤ (w.menuAt M bounds loss).menu.list.bottom.val :=
  (le_max_left loss bounds.order).trans
    (precision_floor (fun _ : Unit => w.display.prepared.cols.m)
      (fun _ : Unit => w.display.prepared.cols.n) (max loss bounds.order)).choose_spec.1

set_option maxHeartbeats 400000 in
/-- The same allowance also covers the integral clearing factors
of the displayed columns. -/
theorem menuAt_columns :
    (↑(w.display.prepared.cols.m * w.display.prepared.cols.n) : ℤ_[2]).valuation ≤
      (w.menuAt M bounds loss).menu.list.bottom.val :=
  (precision_floor (fun _ : Unit => w.display.prepared.cols.m)
    (fun _ : Unit => w.display.prepared.cols.n) (max loss bounds.order)).choose_spec.2 ()

end StageOrder
end
end SectionConjecture.LogBound.TorusSelection.Coverage
