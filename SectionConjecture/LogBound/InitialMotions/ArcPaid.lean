import SectionConjecture.LogBound.InitialMotions.OrdinaryPieces
import SectionConjecture.LogBound.PriceChange.ArcPieceCap

/-!
# Payment of the original H steps before observation

Trcal 194–258 and trchoice 61–107. Read the actual table on the
calendar width of the issued page. Keep the ordinal before flattening
the mode coordinates and charge the ramp at slot zero.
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
    (port : Port L K .arch) (hβ : ι q.β ≠ 0) (Y : V.α → ℂˣ)
    (hl : port.z l ≠ 0) (hr : port.z r ≠ 0) (time : ℂˣ)

local notation "route₀" => A.rampRoute U hβ port.σ Y
  (archSlot port.z l hl j) (archSlot port.z r hr j) time


open Polylogarithm TorusActions TorusCovariance InitialMotions PriceChange.TerminalBudget

local notation "shape₀" => RegisterMatch.Layout.shape
  (Parameters.layout (parameters V T W hR sel anchor) (Request h d))


open ScalarSteps
set_option quotPrecheck false in
local notation "D" => Calendar.width orders r₀ i


set_option maxHeartbeats 400000 in
/-- The lead terminal action is paid before any observations, even
if no archimedean port reads this entry. -/
theorem arcPieces_paid (φ : K →+* qbar) (hd : l ≠ r)
    (hf : ∀ i, Based (f i))
    (H : ∀ v (σ : K →+* completedAt v) i, Bill e v σ (ρ v σ) 0 (-10 * wild v (2 ^ b₀)) (f i))
    (t : L) (m₀ : ℕ) (hP : ∀ z, P z ≠ 0) (hθ : ι θ ≠ 0)
    {extra : ℕ} (order : Fin extra ≃ (shape₀).Q)
    {ramp₀ regular : GrowthBudget K e}
    (ramp_eq : rampPrice D l r j (2 ^ b₀) (A.ordinaryBudget U D P hρ hk true l r e hj) = ramp₀)
    (fare : ∀ z, (A.initial U P f hP hβ hθ true l t j m₀ z).fare e D hρ (2 ^ b₀) ≤ regular) :
    let w := A.arcPieces (l := l) (r := r) U pc D P f hρ hk hj hβ true t m₀ hP hθ order
    (∀ a, (w a).cost.Carries (w a).unit) ∧
      (Schedule.fromPieces orders r₀ i w).cost ≤ sharedFare extra ramp₀ regular := by
  intro w
  constructor
  · intro a
    cases a using Fin.cases with
    | zero =>
      let route := identityRoute (shape₀) (2 ^ b₀) A.physical.rampIndex
      exact ramp_paid D pc route route.left route.right l r j (A.arcRamp U pc D P f e l r t j m₀)
        (A.stored_arcRamp U pc D P f hρ φ hk hd hj hf H t m₀)
    | succ a =>
      let src := A.initial U P f hP hβ hθ true l t j m₀ (order a)
      have pay := A.initial_priced U P f hP hβ hθ true l t j m₀ hf H (order a)
      let route := enter (identityRoots (shape₀) (2 ^ b₀)) (visited order a.succ) (order a)
      exact ofRelative_paid D pc route route.left route.right 1 (src.targetRoot (2 ^ b₀))
        (src.unit pc (order a) e D U.primitive)
        (Source.stored pc (order a) e D U.primitive hρ φ pay)
        one_paid (Source.target_paid e hρ pay)
  · exact Schedule.fromPieces_le orders r₀ i w ramp_eq.le (fun a => fare (order a))

end
end SectionConjecture.LogBound.Coding.SmallColumns.Table
