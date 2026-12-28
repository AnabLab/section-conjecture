import SectionConjecture.LogBound.PriceChange.RoleRamp
import SectionConjecture.LogBound.PriceChange.TerminalOffsets
import SectionConjecture.LogBound.CostedLists.PacketRates

/-!
# The motion rate at the H clock

The time variable is away from both shutter endpoints. Its displacement
charge at height one already bounds the clock slope of the whole ramp.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.Coding.SmallColumns.Table

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux PeriodBounds Arith
open PadicSchanuel Encoding EncodingParameters OutputJets Groups
open Scales PriceBounds JointPlan.Centres FactorialColumns Equations.Jet
open Components Polynomials Brackets MovingGates.Radial RegisterMatch MarkedWindows
open ShutterMonomials ShutterRoots ShutterPairs ScalarGates FullRows
open PriceChange.TerminalBudget (rampPrice rampPrice_h)
open scoped Classical BigOperators

variable {V T W : FI} {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    {p : Nat.Primes} {θ : F} {R h d a m b₀ : ℕ} {ι : F →+* K} {q : Pair V p θ R}
    {b : Polynomials V q.β R} {hR : 1 < R} {sel v : Fin h → V.α} {anchor : Fin h}
    {B : Band} {c k : ℝ} {E : (FixedColumns.equations V T R).α → MvPolynomial V.α K}
    {x : V.α → PowerSeries F} (A : Table ι q b T W d hR sel v anchor a B m c k E x)
    (U : ShutterRoots.Marking (2 ^ b₀) (multiplier p ⌊ramp B k⌋₊ ^ m)
      (code B true R R k) (ι q.β) (ι θ))
    {L : Type} [Fintype L] [DecidableEq L]
    (D : ℕ) (P : V.α → K) {e : L → ℕ+}
    {ρ : (v : Option Nat.Primes) → (K →+* completedAt v) → L → ℝ} {Bρ : L → ℝ}
    (hρ : ∀ i, LocalEstimates.Facet.Rate K (fun v σ => ρ v σ i) (Bρ i))
    (hk : 0 ≤ k) (arc : Bool) (l r : L) {j : ℕ} (hj : 0 < (j : ℤ))

local notation "S₀" => RegisterMatch.Layout.shape
  (Parameters.layout (parameters V T W hR sel anchor) (Request h d))

local notation "w₀" => A.ordinaryBudget U D P hρ hk arc l r e hj


open CostedLists

omit [Fintype L] in
/-- Pass the displacement estimate at the time slot to the actual
monomial price. The root multiplicity and both axis terms stay in the
offset or on the two endpoints. -/
theorem ramp_clock (rt : PacketRates) (clock : L) (hl : clock ≠ l) (hr : clock ≠ r)
    (h : rt.Covers k (Bρ clock + 1)) :
    rt.Covers k (((rampPrice D l r j (2 ^ b₀) (w₀)).slope clock + 1) / 1) := by
  have slope : (rampPrice D l r j (2 ^ b₀) (w₀)).slope clock = (w₀).slope clock := by
    rw [GrowthBudget.slope, rampPrice_h]
    rfl
  rw [slope, div_one]
  obtain ⟨i, hi⟩ := h
  exact ⟨i, (add_le_add
    (A.ordinaryBudget_off U D P hρ hk arc l r hj clock hl hr) le_rfl).trans hi⟩

end
end SectionConjecture.LogBound.Coding.SmallColumns.Table
