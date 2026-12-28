import SectionConjecture.LogBound.CostedLists.DisplacedTable
import SectionConjecture.LogBound.SharedRamp.AxisRamp
import SectionConjecture.LogBound.SharedRamp.RampWeights

/-!
# The actual ordinary ramp at the packet rate

Trchoice 46–88. Use the renamed displacement series at the prescribed
wire, with the two equal orders from the ordinary schedule. The height
test concerns the point before extracting its roots.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.Coding.SmallColumns.Table

noncomputable section

open Filter Real Scales PriceBounds JointPlan.Centres FactorialColumns
open OAI.NumberTheory.Transcendence Groups PadicSchanuel Encoding EncodingParameters
open OutputJets Components Polynomials Brackets MovingGates.Radial Arith PeriodBounds
open RegisterMatch MarkedWindows MvPolynomial
open scoped Classical

variable {K F : Type} [Field K] [Field F] [NumberField F] {V : FI}
  {θ : F} {p : Nat.Primes} {R h : ℕ} {ι : F →+* K} {q : Pair V p θ R}
  {b : Polynomials V q.β R} {T W : FI} {d : ℕ} {hR : 1 < R}
  {sel v : Fin h → V.α} {anchor : Fin h} {a : ℕ} {B : Band} {m : ℕ} {c k : ℝ}
  {E : (FixedColumns.equations V T R).α → MvPolynomial V.α K}
  {x : V.α → PowerSeries F}
open Equations.Jet Polylogarithm

variable (A : Table ι q b T W d hR sel v anchor a B m c k E x)

local notation "S₀" => RegisterMatch.Layout.shape
  (Parameters.layout (parameters V T W hR sel anchor) (Request h d))

open VolumeComparison Puiseux ArcGates ShutterMonomials
open ShutterRoots TorusCovariance
variable [CharZero K] {b₀ : ℕ}
  (U : ShutterRoots.Marking (2 ^ b₀) (multiplier p ⌊ramp B k⌋₊ ^ m)
    (code B true R R k) (ι q.β) (ι θ))
open ScalarGates FullRows ShutterPairs
open Equiv (Perm)
variable {L : Type} [Fintype L] [DecidableEq L]
  {u₀ u : L} {j : ℕ}
  (D : ℕ)
  (P : V.α → K) {e : L → ℕ+}
  [NumberField K]

open OAI.AlgebraicGeometry.ZilberPink HodgeBounds MarkedSystems Transport
open FourierGates DiagramBounds PeriodCalibration PuiseuxBounds
open CostedLists SeedEstimates SeedEstimates.ArchSlice
open CompositeHeights (Airy)

variable {I J L₀ Z : Type} [Fintype I] [Fintype J] [Fintype L₀] [Fintype Z]
    (t : PacketTable I J L₀) (s : J → Shape) (r : J → ℕ)
    (slot : J → Type) [∀ i, Fintype (slot i)] (C : Z → ℝ) (deg : Z → ℕ)
local notation "rt" => PacketTable.rates (PacketTable.displaced t s r slot C deg)

set_option maxHeartbeats 400000 in
/-- Pay the ramp and the stationary slope at any of the occurrences
of this shape. The point majorant and its bound come from
`PacketTable.displaced_axes`. -/
theorem ramp_covers (idx : J) (hs : s idx = S₀) (hr : r idx = R)
    {band : TensorBand} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    (wire : Wire band ℓ σ) (ψ : K →+* qbar) (D₁ : ℕ)
    (a₀ : wire.A ↪ slot idx) (a₁ : slot idx ↪ L)
    (hk : 1 ≤ k) (arc : Bool) (hj : 0 < (j : ℤ))
    (hj₀ : 2 ^ b₀ * j = (e u₀ : ℕ)) (hj₁ : 2 ^ b₀ * j = (e u : ℕ))
    (y : V.α → K) (hy : ∀ i, P i ^ (2 ^ b₀) = y i)
    {H : ℝ} (hH : 1 ≤ H) (hc : ∀ z, 0 ≤ C z)
    (order : Real.log (2 ^ b₀ : ℕ) ≤ (rt).mesh * H)
    (M : Airy qbar)
    (hM : ∀ x : wire.A, ∀ ξ : Emb qbar, x ∉ wire.zeroSlots ξ.base → wire.v.s ξ ≤ M ξ)
    (hcost : (Emb.mean qbar M.val + 1) / H ≤
      ((∑ z, C z) + 1) * (1 + Real.log k) ^ (Finset.univ.sup deg))
    (coord : ∀ i, PhysicalRatios.common V B k R i *
        (2 * Arith.height (rampValues (ι q.β) (ι θ) (multiplier p ⌊ramp B k⌋₊ ^ m)
          (code B true R R k) arc y i) + 1) ≤ (4 + R : ℝ) * H)
    (l : L) :
    let rates := wire.displacement_rate ψ D₁ a₀ a₁ e
    let w := A.ordinaryBudget U D P rates (zero_le_one.trans hk) arc u₀ u e hj
    (rt).Covers k ((w.slope l + 1) / H) ∧ (rt).Covers k ((0 + 1) / H) := by
  intro rates w
  apply t.displaced_ramp s r slot C deg hk hH hc idx wire ψ D₁ a₀ a₁ e M hM hcost
  have pos : 0 < H := zero_lt_one.trans_le hH
  have hsum : ∑ i, ((wire.wireBudget ψ D₁).rename (a₀.trans a₁) e).slope i ≤
      ((∑ i, ((wire.wireBudget ψ D₁).rename (a₀.trans a₁) e).slope i) / H) * H :=
    (div_mul_cancel₀ _ pos.ne').symm.le
  unfold PacketTable.stationary
  rw [hs, hr]
  exact A.ordinaryBudget_axis U D P rates (zero_le_one.trans hk) arc hj hj₀ hj₁ y hy
    hH (by positivity) order hsum coord l

end
end SectionConjecture.LogBound.Coding.SmallColumns.Table
