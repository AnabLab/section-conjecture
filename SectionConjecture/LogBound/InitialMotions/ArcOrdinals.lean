import SectionConjecture.LogBound.InitialMotions.ReplayArc
import SectionConjecture.LogBound.PriceChange.RoleRamp

/-!
# One terminal estimate per arc label

Trcal 194–258 and trchoice 407–441. The reference marking is given
before the ordinal. A choice of roots can change the marked functions,
but preserves their point powers and the tariff of the entire label.
The reference also covers the case of an empty list.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.Coding.SmallColumns.Table

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux PeriodBounds Arith
open PadicSchanuel Encoding EncodingParameters OutputJets Groups
open Scales PriceBounds JointPlan.Centres FactorialColumns Equations.Jet
open Components Polynomials Brackets MovingGates.Radial RegisterMatch MarkedWindows
open ShutterMonomials ShutterRoots ShutterPairs ScalarGates FullRows
open ShutterRoots.Marking (archSlot)
open PriceChange.TerminalBudget (axes rampPrice)
open scoped Classical


open Polylogarithm TorusActions TorusCovariance InitialMotions PriceChange.TerminalBudget
open OAI.AlgebraicGeometry.ZilberPink HodgeBounds CostedLists
open MarkedSystems PuiseuxBounds MovingGates Transport Adapter SeedEstimates
open TorusLevels.PreparedPlan.DirectCommon.IssuedBelts ScalarSteps

variable {K L : Type} [Field K] [NumberField K] [Fintype L] [DecidableEq L]

namespace ReplayArc

variable {k : ℝ} {mesh : L → ℕ+} {clk : L} {φ : K →+* qbar}
    {X : ℕ → ℕ → Type} {extra : ℕ} {term : LabelTerms}
    (d : ReplayArc k mesh clk φ X extra term)

set_option genInjectivity false in
set_option genSizeOfSpec false in
/-- Data that may change from one ordinal to the next. Every root
is compared to the same reference, in the same ordered variables. -/
structure Mark where
  U : ShutterRoots.Marking (2 ^ d.power) (multiplier d.p ⌊ramp d.B k⌋₊ ^ d.m)
    (code d.B true d.R d.R k) (d.ι d.q.β) (d.ι d.θ)
  order : Fin extra ≃ (RegisterMatch.Layout.shape
    (Parameters.layout (parameters d.V d.T d.W d.hR d.sel d.anchor) (Request d.h d.d))).Q
  action : ∀ r i, LabelAction (RegisterMatch.Layout.shape
    (Parameters.layout (parameters d.V d.T d.W d.hR d.sel d.anchor) (Request d.h d.d))) d.power (X r i)
  P : d.V.α → K
  f : d.V.α → Puiseux L K
  same : ∀ i, P i ^ (2 ^ d.power) = d.P i ^ (2 ^ d.power)
  nz : ∀ i, P i ≠ 0
  based : ∀ i, Based (f i)
  freeL : ∀ i, f i ∈ freeOf d.left
  freeR : ∀ i, f i ∈ freeOf d.right
  bill : ∀ v (σ : K →+* completedAt v) i,
    Bill mesh v σ (d.ρ v σ) 0 (-10 * wild v (2 ^ d.power)) (f i)

variable {d}

/-- Reopen the same table at the given ordinal. -/
def Mark.arc (h : d.Mark) : ReplayArc k mesh clk φ X extra term :=
  { d with U := h.U, order := h.order, action := h.action, P := h.P, f := h.f,
           nz := h.nz, based := h.based, freeL := h.freeL, freeR := h.freeR, bill := h.bill }

variable {I : Type} (arcs : I → ReplayArc k mesh clk φ X extra term)

/-- The reference precedes the choice of ordinal and can be used
to price the list without choosing any of its elements. -/
def CommonWith (reference : ReplayArc k mesh clk φ X extra term → Prop) : Prop :=
  ∃ d : ReplayArc k mesh clk φ X extra term,
    reference d ∧ ∃ m : I → d.Mark, ∀ i, arcs i = (m i).arc

variable (d) (D : ℕ) (ramp₀ regular : GrowthBudget K mesh)

/-- The two inequalities used by the charged schedule. -/
def Priced : Prop :=
  rampPrice D d.left d.right d.j (2 ^ d.power)
      (d.A.ordinaryBudget d.U D d.P d.rate d.hk true d.left d.right mesh d.hj) = ramp₀ ∧
  ∀ z, (d.A.initial d.U d.P d.f d.nz d.hβ d.hθ true d.left clk d.j d.timeExponent z).fare
    mesh D d.rate (2 ^ d.power) ≤ regular

/-- The part of the arc invoice that is uniform in all the roots.
The regular pieces are bounded at every marking of the same point. -/
def Covers : Prop :=
  rampPrice D d.left d.right d.j (2 ^ d.power)
      (d.A.ordinaryBudget d.U D d.P d.rate d.hk true d.left d.right mesh d.hj) = ramp₀ ∧
  ∀ h : d.Mark, ∀ z, (d.A.initial h.U h.P h.f h.nz d.hβ d.hθ true d.left clk d.j
    d.timeExponent z).fare mesh D d.rate (2 ^ d.power) ≤ regular

variable {d D ramp₀ regular}

set_option maxHeartbeats 400000 in
/-- Switching markings leaves the ramp budget unchanged and the
same regular budget still majorizes every initial piece. -/
theorem Covers.priced (cover : d.Covers D ramp₀ regular) (h : d.Mark) :
    h.arc.Priced D ramp₀ regular := by
  have same := d.A.ordinaryBudget_same (e := mesh) d.U D d.P d.rate d.hk true
    d.left d.right d.hj h.U h.P h.same
  exact ⟨(congrArg (rampPrice D d.left d.right d.j (2 ^ d.power)) same).trans cover.1, cover.2 h⟩

end ReplayArc
end
end SectionConjecture.LogBound.Coding.SmallColumns.Table
