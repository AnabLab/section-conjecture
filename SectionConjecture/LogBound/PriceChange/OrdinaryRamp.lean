import SectionConjecture.LogBound.PriceChange.RampBudget
import SectionConjecture.LogBound.SharedRamp.Infinity

/-!
# The two ordinary ramps at the issued port

Proof-OrdinaryRun §§3 and 6, trmean 22–31. For each table evaluate
the actual unit stored over the bank field. In the arc case the
time root is a stationary monomial. In the common case it is a
coefficient. Exchanging the ramp arguments reverses only the ramp.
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
    (D : ℕ) (P : V.α → K) (f : V.α → Puiseux L K) {e : L → ℕ+}
    {ρ : (v : Option Nat.Primes) → (K →+* completedAt v) → L → ℝ} {Bρ : L → ℝ}
    (hρ : ∀ i, LocalEstimates.Facet.Rate K (fun v σ => ρ v σ i) (Bρ i))
    {l r : L} {j : ℕ} (hk : 0 ≤ k) (hj : 0 < (j : ℤ))
    (port : Port L K .arch) (hβ : ι q.β ≠ 0) (Y : V.α → ℂˣ)
    (hl : port.z l ≠ 0) (hr : port.z r ≠ 0) (time : ℂˣ)

local notation "route₀" => A.rampRoute U hβ port.σ Y
  (archSlot port.z l hl j) (archSlot port.z r hr j) time

/-- The same coordinates as the stored relative gate, with an exact
additive matrix for the chosen endpoint markings. The pole formula
is independent of the time prescription and the table action. -/
theorem ordinary_additive (φ : K →+* qbar) {μ : AbsoluteValue ℂ ℝ} (hμ : ∀ z, μ z = ‖z‖)
    (hd : l ≠ r) (hle : 2 ^ b₀ * j = (e l : ℕ)) (hre : 2 ^ b₀ * j = (e r : ℕ))
    (hf : ∀ i, Based (f i)) (hfl : ∀ i, f i ∈ freeOf l) (hfr : ∀ i, f i ∈ freeOf r)
    (H : ∀ v (σ : K →+* completedAt v) i, Bill e v σ (ρ v σ) 0 (-10 * wild v (2 ^ b₀)) (f i))
    (hY : ∀ i, port.σ (P i) *
      Complex.exp (Complex.log (1 + eval port.σ port.z (f i)) / (2 ^ b₀ : ℕ)) = Y i)
    (arc : Bool) (t : L) (m₀ : ℕ)
    (ht : if arc then ∃ ht : port.z t ≠ 0, t ≠ l ∧ t ≠ r ∧ time = archSlot port.z t ht m₀
      else port.σ U.time = time)
    {u : L → ℝ} (hh : (A.ordinaryBudget U D P hρ hk arc l r e hj).h none port.σ ≤ u)
    (hz : ∀ i, ‖port.z i‖ < rad e u i)
    (start : TorusActions.Endpoint (2 ^ b₀) (U.values hβ port.σ Y (archSlot port.z l hl j) time))
    (stop : TorusActions.Endpoint (2 ^ b₀) (U.values hβ port.σ Y (archSlot port.z r hr j) time)) :
    let g := if arc then A.arcRamp U pc D P f e l r t j m₀ else A.commonRamp U pc D P f e l r j
    let w := rampPrice D l r j (2 ^ b₀) (A.ordinaryBudget U D P hρ hk arc l r e hj)
    let gate := PriceChange.TerminalBudget.ramp D pc (route₀) start stop l r j g
    w.Carries gate ∧ w.m = axes e l r (1 + 3 * D) ∧ AbsoluteGate port.σ port.z gate ∧
      port.evalM gate.val = ((route₀).port pc μ A.physical.commonCode D start stop).val := by
  intro g w gate
  have hs : Stored φ (A.ordinaryBudget U D P hρ hk arc l r e hj) (upU φ g) := by
    unfold g
    cases arc
    · exact A.stored_commonRamp U pc D P f hρ φ hk hd hj hf H
    · exact A.stored_arcRamp U pc D P f hρ φ hk hd hj hf H t m₀
  have hm : (A.ordinaryBudget U D P hρ hk arc l r e hj).m = axes e l r (1 + 2 * D) :=
    PriceChange.TerminalBudget.relative_axes D l r j hle hre
  refine ⟨PriceChange.TerminalBudget.ramp_paid D pc (route₀) start stop l r j g hs,
    PriceChange.TerminalBudget.rampPrice_axes D l r j hle hre hm,
    PriceChange.TerminalBudget.ramp_eval D port pc A.physical.commonCode (route₀) start stop
      l r j g hs μ hm hh hz hl hr ?_ ?_ ?_⟩
  · rw [A.rampRoute_left]
    rfl
  · rw [A.rampRoute_right]
    rfl
  · unfold g
    cases arc
    · exact A.eval_commonRamp_arch U pc D P f hρ port.σ port.z hk hj hle hre hβ hμ hf hfl hfr
        (H none port.σ) hh hz hl hr time ht Y hY
    · obtain ⟨htn, htl, htr, rfl⟩ := (show ∃ ht : port.z t ≠ 0,
        t ≠ l ∧ t ≠ r ∧ time = archSlot port.z t ht m₀ from ht)
      exact A.eval_arcRamp_arch U pc D P f hρ port.σ port.z hk hj hle hre hβ hμ hf hfl hfr
        (H none port.σ) hh hz hl hr htn htl htr Y hY

end
end SectionConjecture.LogBound.Coding.SmallColumns.Table
