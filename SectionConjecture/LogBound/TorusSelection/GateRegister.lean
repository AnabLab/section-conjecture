import SectionConjecture.LogBound.TorusSelection.OfferedPrices

/-!
# Pricing the common and arc registers

Trchoice 34–88 and trcal 473–475. Use both actual wire embeddings
and the polynomial shape of the separated gate layout. All fixed
coefficients enter before the reservation count is known. The
pool, inverse and disc entries are filled in by the model.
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

local instance instMenuLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance instMenuFacts : Arena.Facts := Arena.Facts.holds

variable [Algebra f.π.F ℂ] {z : LocalAt u} {P : FramePages.{0}} {t : ScalarFormats}

namespace PriceList

/-- The two wire domains in `RoleSlots`. The private slots that do
not occur in the displacement are outside these domains. -/
def wireDomain (Δ : Type) : Bool → Type
  | false => Bool ⊕ Δ
  | true => Option Δ ⊕ (Bool ⊕ Δ)

instance (Δ : Type) [Fintype Δ] (b : Bool) : Fintype (wireDomain Δ b) := by
  cases b <;> unfold wireDomain <;> infer_instance

/-- Apply the displacement estimate using the original embedding
of the corresponding row in its role layout. -/
def wireSlot (Δ : Type) : ∀ b, wireDomain Δ b ↪
    Bool.rec (motive := fun _ => Type) (RoleSlots.Common Δ) (RoleSlots.Arc Δ) b
  | false => RoleSlots.wire
  | true => RoleSlots.arcWire

variable (q : WorkingAt z) (anchor : Fin (2 * f.π.a))
    (frames : FrameList P) (length jets coeff dimension : ℕ)
    {expansion origin depth : ℝ} (hL : 0 ≤ expansion) (hK : 0 ≤ origin)
    (hd : 0 < depth)
    (lower format terminal receiver band : ℕ → ℝ) (bottom : ℕ+) (geom : ℝ)
    (choose : Request (2 * f.π.a) a.d → Choices P.formats t)

local notation "layout₀" => e.gateLayout u.W a.d (lt_of_le_of_lt (Nat.succ_le_of_lt a.hd) a.hR) anchor

/-- The two orders pay for the same pure coordinates and the same
degree `R₀`. No lift is counted until the common fibre is installed
at the reserved count in `ModelCert.atCount`. -/
def atRegister : PriceList q P t where
  frames := frames
  length := length
  jets := jets
  coeff := coeff
  dimension := dimension
  expansion := expansion
  hL := hL
  joint := 0
  origin := origin
  hK := hK
  depth := depth
  hd := hd
  disc := 1
  hH := le_rfl
  lower := lower
  format := format
  terminal := terminal
  receiver := receiver
  bottom := bottom
  band := band
  paths := Bool
  shape _ := (layout₀).shape
  ramp _ := a.R₀
  register := wireDomain (Division.Slots e.Y e.Y f.π.a)
  lifts := Empty
  amount := fun i => nomatch i
  nonneg := fun i => nomatch i
  pool := 0
  inverse := 0
  geom := geom
  pick := fun _ _ _ _ _ ν _ => choose ν

omit [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] in
/-- A request retains its ordinary and H formats on every alternative,
including when the packet or the plan changes. Its active key can
still select a different row and ticket. -/
theorem atRegister_pick (j : ℕ) (g : PricePlan a.r q.E z.B q.t (q.w j)) (i : ℕ)
    (hi : g.threshold ≤ i)
    (packet : Packet a.r q.E q.D z.B (OrdinaryLevels.refineOpens q.Xp q.Hl (q.U₀ j)).W
      q.t i (q.w j).w.q) (ν : Request (2 * f.π.a) a.d) (y : g.Active) :
    (atRegister q anchor frames length jets coeff dimension hL hK hd lower format terminal
      receiver band bottom geom choose).pick j g i hi packet ν y = choose ν :=
  rfl

end PriceList
end Coverage
end
end SectionConjecture.LogBound.TorusSelection
