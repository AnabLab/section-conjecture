import SectionConjecture.LogBound.InitialMotions.ArcInvoice
import SectionConjecture.LogBound.InitialMotions.MarkedArcPieces

/-!
# Original arc of a replay

Fix one table and one marking at the original ordinal. Its tariff
records the common step count. Only the width and label action of the
terminal array depend on the replica and the raw length.
Trcal 194–258 and trchoice 407–441.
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

set_option genInjectivity false in
set_option genSizeOfSpec false in
/-- Arguments of the physical table on one mark. The step order,
the marked functions and their rate are set before any port is given.
The axes use the chart's own depth and time variable. -/
structure ReplayArc (k : ℝ) (mesh : L → ℕ+) (clk : L) (φ : K →+* qbar)
    (X : ℕ → ℕ → Type) (extra : ℕ) (term : LabelTerms) where
  V : FI
  T : FI
  W : FI
  F : Type
  [field : Field F]
  [number : NumberField F]
  p : Nat.Primes
  θ : F
  R : ℕ
  h : ℕ
  d : ℕ
  a : ℕ
  m : ℕ
  power : ℕ
  ι : F →+* K
  q : Pair V p θ R
  b : Polynomials V q.β R
  hR : 1 < R
  sel : Fin h → V.α
  v : Fin h → V.α
  anchor : Fin h
  B : Band
  c : ℝ
  E : (FixedColumns.equations V T R).α → MvPolynomial V.α K
  x : V.α → PowerSeries F
  A : Table ι q b T W d hR sel v anchor a B m c k E x
  U : ShutterRoots.Marking (2 ^ power) (multiplier p ⌊ramp B k⌋₊ ^ m)
    (code B true R R k) (ι q.β) (ι θ)
  order : Fin extra ≃ (RegisterMatch.Layout.shape
    (Parameters.layout (parameters V T W hR sel anchor) (Request h d))).Q
  action : ∀ r i, LabelAction (RegisterMatch.Layout.shape
    (Parameters.layout (parameters V T W hR sel anchor) (Request h d))) power (X r i)
  P : V.α → K
  f : V.α → Puiseux L K
  ρ : (v : Option Nat.Primes) → (K →+* completedAt v) → L → ℝ
  Bρ : L → ℝ
  rate : ∀ i, LocalEstimates.Facet.Rate K (fun v σ => ρ v σ i) (Bρ i)
  left : L
  right : L
  j : ℕ
  timeExponent : ℕ
  hk : 0 ≤ k
  hj : 0 < (j : ℤ)
  hβ : ι q.β ≠ 0
  hθ : ι θ ≠ 0
  nz : ∀ i, P i ≠ 0
  distinct : left ≠ right
  rootL : 2 ^ power * j = (mesh left : ℕ)
  rootR : 2 ^ power * j = (mesh right : ℕ)
  clock : 2 ^ power * timeExponent = (mesh clk : ℕ)
  separate : clk ≠ left ∧ clk ≠ right
  based : ∀ i, Based (f i)
  freeL : ∀ i, f i ∈ freeOf left
  freeR : ∀ i, f i ∈ freeOf right
  bill : ∀ v (σ : K →+* completedAt v) i,
    Bill mesh v σ (ρ v σ) 0 (-10 * wild v (2 ^ power)) (f i)
  terms : term = A.arcTerms term.tariff term.plan term.inv power
  shape : term.tariff.shape term.plan = RegisterMatch.Layout.shape
    (Parameters.layout (parameters V T W hR sel anchor) (Request h d))
  rampOrder : term.tariff.ramp term.plan = R

attribute [instance] ReplayArc.field ReplayArc.number

variable {k : ℝ} {mesh : L → ℕ+} {clk : L} {φ : K →+* qbar}
    {X : ℕ → ℕ → Type} [∀ r i, Fintype (X r i)] [∀ r i, DecidableEq (X r i)]
    {extra : ℕ} {term : LabelTerms} (d : ReplayArc k mesh clk φ X extra term)
    {κ : ℝ} {N : ℕ} (orders : SharedOrders κ N) (r i : ℕ)

/-- Use the original marked table at the width of this window.
These are the pieces stored by chargedArc. -/
def ReplayArc.steps :
    Fin (extra + 1) → Piece K mesh (Fin (Calendar.width orders r i) × X r i) :=
  d.A.arcPieces (l := d.left) (r := d.right) d.U (d.action r i)
    (Calendar.width orders r i) d.P d.f d.rate d.hk d.hj d.hβ true clk
    d.timeExponent d.nz d.hθ d.order

end
end SectionConjecture.LogBound.Coding.SmallColumns.Table
