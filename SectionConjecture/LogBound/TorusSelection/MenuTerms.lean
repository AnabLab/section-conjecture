import SectionConjecture.LogBound.TorusSelection.DeskPrices
import SectionConjecture.LogBound.TorusSelection.PriceWithInk
import SectionConjecture.LogBound.TateSeeds.TateVertical
import SectionConjecture.LogBound.SeedEstimates.PathCalibration

/-!
# One desk table for the seed rules

Trmark 155–220, trchoice 348–425 and trcal 114–189. The finite
moving pages remember their original live plans, code by code.
Each ordinary or H selection receives the whole scalar register.
The register, both rank bounds and the scalar floor precede the budget.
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

local instance instBookLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance instBookFacts : Arena.Facts := Arena.Facts.holds

open Availability FlagGeneration GeometricDetection MarkedSystems FormalFlags
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open CircleSeed.GeometricTree.Ordinary CircleSeed.GeometricTree.Ordinary.Requests
open Seating Period Nonstandard Grid PadCalculus
open FlagInterpolation hiding ht Maps
attribute [local instance] Clarity.holds


open VolumeComparison Puiseux Arith MovingGates JointPlan

variable [Tangent.Current]

/-- Preassigned reference marks for the moving pages. The tags can
be repeated. Their neighbourhoods will be chosen using these same
compact sets by `FramePages.onWindows`. -/
structure DeskFrames where
  Z : Type
  [finite : Finite Z]
  K : Z → IntermediateField ℚ ℂ
  P : ∀ t, Desk (K t) → Prop
  D : ∀ t, Subtype (P t)
  ok : ∀ t, CircleSeed.GeometricTree.Ordinary.Inputs (P t)
  s : ∀ t, LivePlan (ok t) (D t)
  N : ∀ t, (s t).plan.tree.Code → ℕ
  det : ∀ t, (s t).plan.tree.Code → ℕ
  cover : ∀ t c, FrameCover (CircleSeed.GeometricTree.Ordinary.Requests.frameAt (s t).plan c) (N t c) (det t c)
  [tags : ∀ t c, Finite (cover t c).Tag]
  compact : ∀ t c j, IsCompact ((cover t c).V j)

attribute [instance] DeskFrames.finite DeskFrames.tags

/-- Use the given frame covers and their compact sets for all the live plans. -/
abbrev DeskFrames.pages (w : DeskFrames) :=
  LivePlan.pages w.s w.N w.det w.cover w.compact

/-- Data of the interpolation at the reference stops. A size and
weight are attached even to tags not used at this packet. -/
structure DeskStops (r : FramePages.{0}) where
  y : ∀ t j, (r.formats.P t j).Y
  design : ∀ t j, PathDesign (r.formats.block t j).gen (y t j)
  marked : ∀ t c j, (r.frames t c).P.base (y t ⟨c,j⟩) ∈ (r.frames t c).V j
  names : ∀ t c j, (design t ⟨c,j⟩).name = (r.frames t c).G.name
  steps : ∀ t, r.B t → ℕ
  size : ∀ t, (Σ c, (r.frames t c).Tag) → ℝ
  weight : ∀ t, r.B t → ℕ
  grade : r.Z → ℕ

variable [Algebra f.π.F ℂ] {z : LocalAt u} {q : WorkingAt z}

/-- The remaining numerical data consist of fixed estimates on the
paths and on the working boxes. They contain no rates, budgets, ink,
root orders or packet-dependent choices. -/
structure MenuBounds where
  length : ℕ
  jets : ℕ
  coeff : ℕ
  expansion : ℝ
  origin : ℝ
  depth : ℝ
  hd : 0 < depth
  format : ℕ → ℝ
  terminal : ℕ → ℝ
  receiver : ℕ → ℝ
  bottom : ℕ+
  band : ℕ → ℝ
  cutback : ℕ
  scalarWeight : ℕ
  scalarRadius : ℝ

/-- One pair of moving codes per request. Each scalar format has
the full ordered register, so only one scalar format is required. -/
structure SeedMenu (q : WorkingAt z) where
  frames : DeskFrames
  stops : DeskStops frames.pages
  bounds : MenuBounds
  select : Request (2 * f.π.a) a.d → frames.Z × frames.Z

namespace SeedMenu

variable (w : SeedMenu q)

/-- The rank counts the complete integral panels on both copies of
the scalar register, before the quotient to one line per label. -/
def scalarRank (u : RegisterAt a) : ℕ :=
  (registerFormats u Unit).rankBound ()

/-- Each power contributes all its columns to the rank charged on the grid. -/
theorem scalarRank_eq (u : RegisterAt a) :
    scalarRank u = ∑ j, (2 * JointPlan.Centres.FactorialColumns.scalarPower
      e.gatePoints e.gateGenerators u.W (2 * f.π.a) a.d a.R₀ j + 1) :=
  ScalarColumns.full_rank Unit (e.gateSystems u.W a.d a.R₀) _ ()

/-- Number of independent coordinates in the larger of the two
substitutions, also allowing for the original parameter space. -/
def dimension (e : Setup l) : ℕ :=
  max (Fintype.card (PriceList.wireDomain (Division.Slots e.Y e.Y f.π.a) true))
    (Fintype.card e.Y + Fintype.card e.Y)

/-- Use the same scalar weight in the grid and rank allowances. -/
def probe : ℕ := max (scalarRank u) w.bounds.scalarWeight

/-- Either role uses the same scalar invoice and a preassigned desk. -/
def choose (ν : Request (2 * f.π.a) a.d) : (w.frames.Z × Unit) × (w.frames.Z × Unit) :=
  (((w.select ν).1, ()), ((w.select ν).2, ()))

/-- First select the stops and the arithmetic layout. The model
then supplies the common and origin coefficients via `atBoth`. -/
def menu : PriceMenu q :=
  let r := w.frames
  let b := w.bounds
  let t := w.stops
  let table := FrameList.atStops r.pages t.y t.design t.steps t.size t.weight
    t.grade (fun _ : Unit => w.probe)
  let hp : 0 < f.π.a := x.positive.trans_le f.dimension
  let anchor : Fin (2 * f.π.a) := ⟨0, Nat.mul_pos (by decide) hp⟩
  PriceMenu.atDesk q r.s r.N r.det r.cover r.compact table anchor
    b.length (max (max CuspRoute.firstJets Moving.firstJets) b.jets) b.coeff (dimension e)
    (le_max_left 0 b.expansion) (le_max_left 0 b.origin) b.hd
    (fun _ => b.scalarRadius) b.format b.terminal b.receiver b.band b.bottom
    (dimension e * geo (fun _ : Unit => 1) (fun _ => 1)) w.choose b.cutback

/-- The post-reservation depth must also cover the pitch coefficient.
That coefficient is bounded by the moving floor on every format. -/
def floor (_ : w.menu.scalar.Z) : ℝ :=
  max w.bounds.scalarRadius (w.menu.list.jets : ℝ)

/-- The probe bounds the rank of each scalar format on the full register. -/
theorem probe_covers (i : w.menu.scalar.Z) : w.menu.scalar.rankBound i ≤ w.probe := by
  exact le_max_left (scalarRank u) w.bounds.scalarWeight

/-- Every alternative of the packet uses the two desks selected for its request. -/
theorem pick (j : ℕ) (g : PricePlan a.r q.E z.B q.t (q.w j)) (i : ℕ)
    (hi : g.threshold ≤ i)
    (packet : Packet a.r q.E q.D z.B (OrdinaryLevels.refineOpens q.Xp q.Hl (q.U₀ j)).W
      q.t i (q.w j).w.q) (ν : Request (2 * f.π.a) a.d) (y : g.Active) :
    w.menu.list.pick j g i hi packet ν y = w.choose ν := rfl

end SeedMenu
end Coverage
end
end SectionConjecture.LogBound.TorusSelection
