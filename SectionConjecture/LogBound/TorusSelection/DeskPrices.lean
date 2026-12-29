import SectionConjecture.LogBound.TorusSelection.GateRegister
import SectionConjecture.LogBound.TorusSelection.StopFrames
import SectionConjecture.LogBound.TorusSelection.MenuPrice
import SectionConjecture.LogBound.SeedEstimates.FullScalar
import SectionConjecture.LogBound.SeedEstimates.PlanPages

/-!
# The menu of the selected live plans

Trmark 7–19, 53–64 and trchoice 348–425. Index the two desk
choices before the packet. Use the code at the moving seat and
the entire scalar register, including its repeated columns.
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


open CostedLists SeedEstimates PricePlan PriceChange
open TourFormats.ScalarBills MarkedDraws JointPlan.Centres OperandLetters
open OAI.AlgebraicGeometry.ZilberPink Schanuel Presentation CAT Circuit
open HodgeBounds Transport PeriodCalibration ArchSlice Wire.Letters
open TourFormats CircleSeed OrdinaryTree RootedSweep Construction
open scoped Grid Alphabet

local instance instDeskLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance instDeskFacts : Arena.Facts := Arena.Facts.holds

open Availability FlagGeneration GeometricDetection MarkedSystems FormalFlags
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open CircleSeed.GeometricTree.Ordinary CircleSeed.GeometricTree.Ordinary.Requests
open Seating Period Nonstandard Grid PadCalculus
open FlagInterpolation hiding ht Maps
attribute [local instance] Clarity.holds

/-- The scalar register orders the final lines. The input at each label
uses all the columns of its symmetric power, including both copies of
each shared source. This choice is independent of the packet. -/
abbrev registerFormats (u : RegisterAt a) (S : Type) [Finite S] : ScalarFormats :=
  ScalarColumns.fullFormats S (e.gateSystems u.W a.d a.R₀)
    (JointPlan.Centres.FactorialColumns.scalarPower e.gatePoints e.gateGenerators u.W
      (2 * f.π.a) a.d a.R₀)

namespace PriceMenu

variable [Algebra f.π.F ℂ] {z : LocalAt u} (q : WorkingAt z)
    [Tangent.Current] {Z S : Type} [Finite Z] [Finite S]
    {K : Z → IntermediateField ℚ ℂ} {P : ∀ z, Desk (K z) → Prop}
    {D : ∀ z, Subtype (P z)} {ok : ∀ z, CircleSeed.GeometricTree.Ordinary.Inputs (P z)}
    (s : ∀ z, LivePlan (ok z) (D z))
    (N bound : ∀ z, (s z).plan.tree.Code → ℕ)
    (frames : ∀ z c, FrameCover (CircleSeed.GeometricTree.Ordinary.Requests.frameAt (s z).plan c) (N z c) (bound z c))
    [tags : ∀ z c, Finite (frames z c).Tag]
    (compact : ∀ z c j, IsCompact ((frames z c).V j))

variable (routeTable : FrameList (LivePlan.pages s N bound frames compact).onWindows)
    (anchor : Fin (2 * f.π.a))
    (length jets coeff dimension : ℕ)
    {expansion origin depth : ℝ} (hL : 0 ≤ expansion) (hK : 0 ≤ origin)
    (hd : 0 < depth)
    (lower format terminal receiver band : ℕ → ℝ) (bottom : ℕ+) (geom : ℝ)
    (choose : Request (2 * f.π.a) a.d → (Z × S) × (Z × S)) (cutback : ℕ)

/-- The scalar choices need not be indexed by the moving desk. Every
choice books the full inputs before their top quotients. -/
def atDesk : PriceMenu q where
  frames := (LivePlan.pages s N bound frames compact).onWindows
  scalar := registerFormats u S
  list := PriceList.atRegister (t := registerFormats u S) q anchor routeTable
    length jets coeff dimension hL hK hd
    lower format terminal receiver band bottom geom choose
  depth := cutback

local notation "menu₀" => atDesk q s N bound frames compact routeTable anchor length jets coeff
  dimension hL hK hd lower format terminal receiver band bottom geom choose cutback

/-- The bins at any landing use the original moving code with the
same index as the reserved frame. -/
abbrev seats (t : Z) {R : (s t).plan.tree.Code → ℕ → Type} {region : ℕ → Region}
    (pick : ∀ c i, R c (region i).len) :
    ∀ c, LeafSeat ((menu₀).frames.index t) R region ((menu₀).frames.n t c) :=
  LivePlan.seats s N bound frames compact t (band := region) pick

omit [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] in
/-- Both halves of the preselected desk pair survive on every
alternative of the issued packet. -/
theorem atDesk_pick (j : ℕ) (g : PricePlan a.r q.E z.B q.t (q.w j)) (i : ℕ)
    (hi : g.threshold ≤ i)
    (packet : Packet a.r q.E q.D z.B (OrdinaryLevels.refineOpens q.Xp q.Hl (q.U₀ j)).W
      q.t i (q.w j).w.q) (ν : Request (2 * f.π.a) a.d) (y : g.Active) :
    (menu₀).list.pick j g i hi packet ν y = choose ν := rfl

end PriceMenu
end Coverage
end
end SectionConjecture.LogBound.TorusSelection
