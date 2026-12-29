import SectionConjecture.LogBound.TorusSelection.MenuTerms
import SectionConjecture.LogBound.SeedEstimates.VisitBounds

/-!
# Use the original marked stops in a seed menu

Trmark 155–220. Use the original fibre for the tag set of each
moving code. The selected neighbourhood of each singleton then
determines a simultaneous bound on its reference vertices. The
two choices per request can use the same family of live plans.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusSelection

noncomputable section

open SAV AV Vertical TorusCharts IntermediateField Filter Topology
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV Marking AffinePackets Fibres SmallDivision
open Counterexample.Coordinates.Prepared

attribute [local instance] Counterexample.Coordinates.completedAlgebra


open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open Counterexample.Original.Charts
open AV.Local Vertical.Coefficients RowAssembly
open Counterexample Counterexample.Coordinates
open MarkedSelection TorusCharts MarkedTransfer Vertical Division

namespace Coverage

open TorusLevels OAI.NumberTheory.Transcendence.Groups
open scoped Classical



open CostedLists SeedEstimates PricePlan PriceChange
open TourFormats.ScalarBills MarkedDraws JointPlan.Centres OperandLetters
open OAI.AlgebraicGeometry.ZilberPink Schanuel Presentation CAT Circuit
open HodgeBounds Transport PeriodCalibration ArchSlice Wire.Letters
open TourFormats CircleSeed OrdinaryTree RootedSweep Construction
open scoped Grid Alphabet

local instance instStopMenuLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance instStopMenuFacts : Arena.Facts := Arena.Facts.holds

open Availability FlagGeneration GeometricDetection MarkedSystems FormalFlags
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open CircleSeed.GeometricTree.Ordinary CircleSeed.GeometricTree.Ordinary.Requests
open Seating Period Nonstandard Grid PadCalculus
open FlagInterpolation hiding ht Maps
attribute [local instance] Clarity.holds



open GeneratingLine MarkedCharts HallFrames Wire.ReferenceFeet TraceCharts PuiseuxBounds
open scoped Polynomial
local instance instStopMenuDigit : Digit := ⟨2, Nat.prime_two⟩

/-- All the marked data of one ordered tower, before the
visible level and before the choice of an occupied bin. -/
structure StopColumn (I : Type) [Fintype I] [DecidableEq I] where
  N : ℕ
  det : ℕ
  cover : FrameCover I N det
  [finite : Finite cover.Tag]
  compact : ∀ j, IsCompact (cover.V j)
  y : cover.Tag → cover.P.Y
  marked : ∀ j, cover.P.base (y j) ∈ cover.V j
  design : ∀ j, PathDesign cover.G.block.gen (y j)
  names : ∀ j, (design j).name = cover.G.name
  steps : ℕ
  length : ℕ
  size : ℝ

attribute [instance] StopColumn.finite

namespace StopColumn



variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
    {G : AbVar k} {g N : ℕ} {U₀ : Universal G g} {U : ScalarOpen U₀.family}
    {K L : Type} [Field K] [Field L]
    [Algebra (MvPolynomial (Fin g) U.C.R) K] [Algebra K L]
    {H : Centre U N K L} {σ : k →+* ℂ}
    {O : OriginChart G} {r₀ : U₀.family.Normalized O} {ι : Type} {z₀ : ι → O.R}
    {R : Type} [CommRing R] [IsDomain R]
    {f : MvPolynomial (Fin (g + (model G).dim)) k →+* H.ring} {A : RationalChart f}
    {p : H.ring[X] →+* R} {q : R →+* H.ring} {D : MovingChart A p q}
    {z : H.ring →+* ℂ} {hσ : ∀ i : k, z (f (MvPolynomial.C i)) = σ i}
    {C : Cage (D.orderedHall σ z hσ)}
    {I : Type} [Fintype I] [DecidableEq I]
    {T : Type} [TopologicalSpace T] {P : MarkedLines T}
    {π : T → (D.orderedHall σ z hσ).Pt} {Y : VariationTuple}
    {V : TensorPresentation Y I} {arm : ∀ j, Pass C.W (Y.U j)}
    {place : Placement C P (fun t => (π t).toRingHom)}
    {n det bound : ℕ} {F : NamedFrame V arm place n det bound}
    {n₀ : ℕ}


variable {aux : C.aux = 1}
    (u : TowerStops σ r₀ z₀ D F n₀ aux)

    (cov : IsCoveringMap π) [Finite H.Fibre]

/-- A tag per original lift. Replacing its compact singleton by
the very window used in `PriceMenu.atDesk` gives the reference
neighbourhood in `TowerStops.neighbourhoods`. -/
abbrev raw :=
  F.cover cov (fun j : H.Fibre => {P.base (u.y j)})

/-- Choose a compact neighbourhood of the original marked point at this lift. -/
def window (j : H.Fibre) :=
  ((raw u cov).compact_window j isCompact_singleton).choose

/-- The marked point lies in the interior of its chosen window. -/
lemma near (j : H.Fibre) : window u cov j ∈ 𝓝 (P.base (u.y j)) :=
  mem_nhdsSet_iff_forall.mp
    ((raw u cov).compact_window j isCompact_singleton).choose_spec.2 _ (Set.mem_singleton _)

set_option maxHeartbeats 400000 in
/-- Use the actual number of excursions and the uniform vertex
bound of the selected interpolation. -/
def ofTower : StopColumn I where
  N := n
  det := bound
  cover := raw u cov
  compact _ := isCompact_singleton
  y := u.y
  marked _ := Set.mem_singleton _
  design := u.design
  names := u.name
  steps := u.tour.m
  length := u.tour.n
  size := (u.neighbourhoods id (window u cov) (near u cov)).choose

set_option maxHeartbeats 400000 in
/-- The window at every reference is the same one used to
obtain the size on the reservation. -/
theorem regions :
    ∃ (r ε : ℝ) (U : H.Fibre → Set T), 0 ≤ (ofTower u cov).size ∧ 0 < r ∧ 0 < ε ∧
      (∀ j, U j ∈ 𝓝 (P.base (u.y j))) ∧
      u.InRegions id (window u cov) (ofTower u cov).size r ε U :=
  (u.neighbourhoods id (window u cov) (near u cov)).choose_spec

end StopColumn

namespace DeskFrames

variable [Tangent.Current] {Z : Type} [Finite Z]
    {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
    {D : Subtype P} {ok : CircleSeed.GeometricTree.Ordinary.Inputs P}
    (s : Z → LivePlan ok D)
    (t : ∀ z c, StopColumn (CircleSeed.GeometricTree.Ordinary.Requests.frameAt (s z).plan c))

/-- Both ordinary and H plans have their own fuel and code order. -/
def ofPlans : DeskFrames where
  Z := Z
  K _ := K
  P _ := P
  D _ := D
  ok _ := ok
  s := s
  N z c := (t z c).N
  det z c := (t z c).det
  cover z c := (t z c).cover
  compact z c := (t z c).compact

/-- Retain the design, names and excursion count of each ordered column. -/
def stopsOfPlans (weight : ∀ z, (s z).plan.tree.Code → ℕ)
    (grade : Z → ℕ) : DeskStops (ofPlans s t).pages where
  y z j := (t z j.1).y j.2
  design z j := (t z j.1).design j.2
  marked z c := (t z c).marked
  names z c := (t z c).names
  steps z c := (t z c).steps
  size z j := (t z j.1).size
  weight := weight
  grade := grade

/-- The bound includes all the selected tours, including unused codes. -/
theorem lengths : ∃ n : ℕ, ∀ z c, (t z c).length ≤ n := by
  obtain ⟨n, hn⟩ := (Set.finite_range
    (fun j : Σ z, (s z).plan.tree.Code => (t j.1 j.2).length)).bddAbove
  exact ⟨n, fun z c => hn ⟨⟨z,c⟩, rfl⟩⟩


end DeskFrames

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra.IsAlgebraic ℚ k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {l : o.Charts f.π.toProjector}


variable {e : Setup l} {a : StageAt e} {u : RegisterAt a}
    [Algebra f.π.F ℂ] {z : LocalAt u} (q : WorkingAt z)

namespace SeedMenu

variable [Tangent.Current] {Z : Type} [Finite Z]
    {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
    {D : Subtype P} {ok : CircleSeed.GeometricTree.Ordinary.Inputs P}
    (s : Z → LivePlan ok D)
    (t : ∀ z c, StopColumn (CircleSeed.GeometricTree.Ordinary.Requests.frameAt (s z).plan c))
    (weight : ∀ z, (s z).plan.tree.Code → ℕ) (grade : Z → ℕ) (b : MenuBounds)
    (which : Request (2 * f.π.a) a.d → Z × Z)

/-- Select the entire finite menu before the regime. Both lists
include the lengths of all the interpolated routes. -/
def ofPlans : SeedMenu q where
  frames := DeskFrames.ofPlans s t
  stops := DeskFrames.stopsOfPlans s t weight grade
  bounds := { b with length := max b.length (DeskFrames.lengths s t).choose }
  select := which

local notation "m₀" => ofPlans q s t weight grade b which

/-- No count of lifts or sheets occurs in this bound. -/
theorem length_bound (v : Z) (c : (s v).plan.tree.Code) :
    (t v c).length ≤ (m₀).menu.list.length :=
  ((DeskFrames.lengths s t).choose_spec v c).trans (le_max_right _ _)

/-- The two selected plans use a single scalar format. -/
theorem choices (ν : Request (2 * f.π.a) a.d) :
    (m₀).choose ν = (((which ν).1, ()), ((which ν).2, ())) := rfl

end SeedMenu
end Coverage
end
end SectionConjecture.LogBound.TorusSelection
