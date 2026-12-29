import SectionConjecture.LogBound.InitialMotions.ArcPaid
import SectionConjecture.LogBound.PriceChange.ArcPieces

/-!
# Read the issued arc schedule at every marked port

Trchoice 407–421 and trcal 194–258. One list of pieces pays for
the ramp and all pure steps. Its reading domain is the actual
root and radius test with the marked step on the ordered walk.
The terminal list has no argument for choosing a port.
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

variable {V T W : FI} {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    {p : Nat.Primes} {θ : F} {R h d a m b₀ : ℕ} {ι : F →+* K} {q : Pair V p θ R}
    {b : Polynomials V q.β R} {hR : 1 < R} {sel v : Fin h → V.α} {anchor : Fin h}
    {B : Band} {c k : ℝ} {E : (FixedColumns.equations V T R).α → MvPolynomial V.α K}
    {x : V.α → PowerSeries F} (A : Table ι q b T W d hR sel v anchor a B m c k E x)
    (U : ShutterRoots.Marking (2 ^ b₀) (multiplier p ⌊ramp B k⌋₊ ^ m)
      (code B true R R k) (ι q.β) (ι θ))
    {L Λ : Type} [Fintype L] [DecidableEq L] [Fintype Λ] [DecidableEq Λ]
    (pc : LabelAction (RegisterMatch.Layout.shape
      (Parameters.layout (parameters V T W hR sel anchor) (Request h d))) b₀ Λ)
    {κ : ℝ} {N : ℕ} (orders : SharedOrders κ N) (r₀ i : ℕ) (P : V.α → K) (f : V.α → Puiseux L K) {e : L → ℕ+}
    {ρ : (v : Option Nat.Primes) → (K →+* completedAt v) → L → ℝ} {Bρ : L → ℝ}
    (hρ : ∀ i, LocalEstimates.Facet.Rate K (fun v σ => ρ v σ i) (Bρ i))
    {l r : L} {j : ℕ} (hk : 0 ≤ k) (hj : 0 < (j : ℤ))
    (port : Port L K .arch) (hβ : ι q.β ≠ 0)

open Polylogarithm TorusActions TorusCovariance InitialMotions PriceChange.TerminalBudget

local notation "shape₀" => RegisterMatch.Layout.shape
  (Parameters.layout (parameters V T W hR sel anchor) (Request h d))

open ScalarSteps
set_option quotPrecheck false in
local notation "D" => Calendar.width orders r₀ i

set_option maxHeartbeats 400000 in
/-- The physical step test at a port of this table. The root equations
and two other markings are for the same ordered walk. -/
def ArcAt {extra : ℕ} (order : Fin extra ≃ (shape₀).Q) (t : L) (m₀ : ℕ)
    (raw : Fin (extra + 1) → Matrix (Fin (Calendar.width orders r₀ i) × Λ) (Fin (Calendar.width orders r₀ i) × Λ) ℂ) : Prop :=
  ∃ (μ : AbsoluteValue ℂ ℝ) (vx : V.α → ℂˣ)
    (hleft : port.z l ≠ 0) (hright : port.z r ≠ 0) (tm : ℂˣ)
    (other : TorusActions.Endpoint (2 ^ b₀) (U.values hβ port.σ vx (archSlot port.z l hleft j) tm))
    (other' : TorusActions.Endpoint (2 ^ b₀) (U.values hβ port.σ vx (archSlot port.z r hright j) tm))
    (u : L → ℝ), (∀ z, μ z = ‖z‖) ∧
    (∀ a, port.σ (P a) *
      Complex.exp (Complex.log (1 + eval port.σ port.z (f a)) / (2 ^ b₀ : ℕ)) = vx a) ∧
    (∃ ht : port.z t ≠ 0, t ≠ l ∧ t ≠ r ∧ tm = archSlot port.z t ht m₀) ∧
    (A.ordinaryBudget U D P hρ hk true l r e hj).h none port.σ ≤ u ∧
    (∀ a, ‖port.z a‖ < rad e u a) ∧
    let path := A.rampRoute U hβ port.σ vx
      (archSlot port.z l hleft j) (archSlot port.z r hright j) tm
    let X := chooseSide (s := shape₀) true path.left other
    let Z := chooseSide (s := shape₀) true path.right other'
    ∀ s : Fin (extra + 1), AtStep pc D true (walk order X Z s.succ) (walk order X Z s.castSucc) μ
      (Fin.cons (α := fun _ => (shape₀).Q) A.physical.rampIndex order s)
      (Fin.cons (α := fun _ => (shape₀).Code) A.physical.commonCode (fun _ => 0) s)
      (raw s)

set_option maxHeartbeats 400000 in
/-- Install the table's fixed list. Its price needs no port witness.
Every port and matrix satisfying the step test reads this very list. -/
def chargedArc {extra : ℕ} (order : Fin extra ≃ (shape₀).Q) (t : L) (m₀ : ℕ)
    (φ : K →+* qbar) (hd : l ≠ r)
    (hle : 2 ^ b₀ * j = (e l : ℕ)) (hre : 2 ^ b₀ * j = (e r : ℕ))
    (hf : ∀ i, Based (f i)) (hfl : ∀ i, f i ∈ freeOf l) (hfr : ∀ i, f i ∈ freeOf r)
    (H : ∀ v (σ : K →+* completedAt v) i, Bill e v σ (ρ v σ) 0 (-10 * wild v (2 ^ b₀)) (f i))
    (hP : ∀ z, P z ≠ 0) (hθ : ι θ ≠ 0)
    (htime : 2 ^ b₀ * m₀ = (e t : ℕ))
    {ramp₀ regular : GrowthBudget K e}
    (ramp_eq : rampPrice D l r j (2 ^ b₀) (A.ordinaryBudget U D P hρ hk true l r e hj) = ramp₀)
    (fare : ∀ z, (A.initial U P f hP hβ hθ true l t j m₀ z).fare e D hρ (2 ^ b₀) ≤ regular) :
    ArcPieces orders r₀ i extra ramp₀ regular
      (fun p => A.ArcAt (e := e) (l := l) (r := r) U pc orders r₀ i P f hρ hk hj p hβ order t m₀) := by
  have paid := A.arcPieces_paid U pc orders r₀ i P f hρ hk hj hβ φ hd hf H
    t m₀ hP hθ order ramp_eq fare
  refine ⟨A.arcPieces (l := l) (r := r) U pc D P f hρ hk hj hβ true t m₀ hP hθ order,
    paid.1, paid.2, ?_⟩
  intro p raw used
  obtain ⟨μ, Y, hl, hr, time, a, b, u, hμ, hY, ht, hh, hz, marked⟩ := used
  have h := A.fixed_read U pc D P f hρ hk hj p hβ Y hl hr time φ hμ hd hle hre hf hfl hfr
    H hY true t m₀ (by simpa using ht) hh hz hP hθ (fun _ => htime) order a b
  exact h.2.2.2 raw marked

end
end SectionConjecture.LogBound.Coding.SmallColumns.Table
