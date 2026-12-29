import SectionConjecture.LogBound.InitialMotions.OrdinaryPieces
import SectionConjecture.LogBound.PriceChange.ArcPieceCap

/-!
# Single steps for the H terminal invoice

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
/-- The same pieces used in the arc comparison pay the issued reset
at its shared price. Supply the regular inequality from `arc_prefix`
and the ramp identity from `ordinary_ramp_same` for a new marking. -/
theorem issued_arc_pieces (φ : K →+* qbar) {μ : AbsoluteValue ℂ ℝ} (hμ : ∀ z, μ z = ‖z‖)
    (hd : l ≠ r) (hle : 2 ^ b₀ * j = (e l : ℕ)) (hre : 2 ^ b₀ * j = (e r : ℕ))
    (hf : ∀ i, Based (f i)) (hfl : ∀ i, f i ∈ freeOf l) (hfr : ∀ i, f i ∈ freeOf r)
    (H : ∀ v (σ : K →+* completedAt v) i, Bill e v σ (ρ v σ) 0 (-10 * wild v (2 ^ b₀)) (f i))
    (hY : ∀ i, port.σ (P i) *
      Complex.exp (Complex.log (1 + eval port.σ port.z (f i)) / (2 ^ b₀ : ℕ)) = Y i)
    (t : L) (m₀ : ℕ) (ht : ∃ ht : port.z t ≠ 0, t ≠ l ∧ t ≠ r ∧ time = archSlot port.z t ht m₀)
    {u : L → ℝ} (hh : (A.ordinaryBudget U D P hρ hk true l r e hj).h none port.σ ≤ u)
    (hz : ∀ z, ‖port.z z‖ < rad e u z)
    (hP : ∀ z, P z ≠ 0) (hθ : ι θ ≠ 0) (htime : 2 ^ b₀ * m₀ = (e t : ℕ))
    {extra : ℕ} (order : Fin extra ≃ (shape₀).Q)
    (other : TorusActions.Endpoint (2 ^ b₀) (U.values hβ port.σ Y (archSlot port.z l hl j) time))
    (other' : TorusActions.Endpoint (2 ^ b₀) (U.values hβ port.σ Y (archSlot port.z r hr j) time))
    {ramp₀ regular : GrowthBudget K e}
    (ramp_eq : rampPrice D l r j (2 ^ b₀) (A.ordinaryBudget U D P hρ hk true l r e hj) = ramp₀)
    (fare : ∀ z, (A.initial U P f hP hβ hθ true l t j m₀ z).fare e D hρ (2 ^ b₀) ≤ regular)
    (raw : Fin (extra + 1) → Matrix (Fin D × Λ) (Fin D × Λ) ℂ)
    (marked :
      let X := chooseSide (s := shape₀) true (route₀).left other
      let Z := chooseSide (s := shape₀) true (route₀).right other'
      ∀ a : Fin (extra + 1), AtStep pc D true (walk order X Z a.succ) (walk order X Z a.castSucc) μ
        (Fin.cons (α := fun _ => (shape₀).Q) A.physical.rampIndex order a)
        (Fin.cons (α := fun _ => (shape₀).Code) A.physical.commonCode (fun _ => 0) a)
        (raw a)) :
    ∃ w : Fin (extra + 1) → Piece K e (Fin D × Λ),
      (∀ a, (w a).Reads port (raw a)) ∧
      (∀ a, (w a).cost.Carries (w a).unit) ∧
      ramp₀.m = axes e l r (1 + 3 * D) ∧
      (Schedule.fromPieces orders r₀ i w).cost ≤ sharedFare extra ramp₀ regular := by
  obtain ⟨w, hramp, hm, hf₀, hw⟩ :=
    A.ordinary_pieces U pc D P f hρ hk hj port hβ Y hl hr time φ hμ hd hle hre hf hfl hfr
      H hY true t m₀ (by simpa using ht) hh hz hP hθ (fun _ => htime) order other other'
  have read := hw raw marked
  refine ⟨w, read, fun a => (read a).paid, ramp_eq ▸ hm, ?_⟩
  exact Schedule.fromPieces_le orders r₀ i w (hramp.trans ramp_eq).le
    (fun a => (hf₀ a).le.trans (fare (order a)))

end
end SectionConjecture.LogBound.Coding.SmallColumns.Table
