import SectionConjecture.LogBound.ReceiverSize.Values
import SectionConjecture.LogBound.ReceiverRamp.Identify

/-!
# Magnitudes of the actual receiver run

Proof-OrdinaryRun §§6 and 7. Read the sizes using the common
marking. The arc side need not repeat the estimate.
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


open VolumeComparison Puiseux ArcGates ShutterMonomials
open ShutterRoots TorusCovariance
open LocalWeights LocalWeights.UltrametricAbsoluteValue ReceiverRamp
open InitialMotions MarkedWires EndpointFlags TerminalFrames
variable [HasFullValueGroup] [CharZero K] [NumberField K] {G : Region}
  (U : ShutterRoots.Marking (2 ^ G.len) (multiplier p ⌊ramp B k⌋₊ ^ m)
    (code B true R R k) (ι q.β) (ι θ))
  {L M : Type} [Fintype L] [DecidableEq L] [Fintype M] [DecidableEq M]
  (l : ReceiverRamp.Ramp L p (2 ^ G.len)) (r : ReceiverRamp.Ramp M p (2 ^ G.len))
  (σ : K →+* completedAt (some p)) (τ : completedAt (some p) →+* ℂ)
  (P : V.α → K) (f : V.α → Puiseux L K)
  {ρ : (v : Option Nat.Primes) → (K →+* completedAt v) → L → ℝ} {Rρ : L → ℝ}
  (hρ : ∀ i, LocalEstimates.Facet.Rate K (fun v σ => ρ v σ i) (Rρ i))
  (hk : 0 ≤ k) (hN : ¬ p.val ∣ 2 ^ G.len)
  (hν : ∀ x, ν (τ x) = ‖x‖) (odd : ν (2 : ℂ) = 1)
  (Y Y' : V.α → ℂˣ) (t₀ : ℂˣ) (t : M) (j : ℕ)
  (ht₀ : τ (σ U.time) = t₀)
  (ht : r.z t ≠ 0) (hut : r.u ≠ t) (hj : 2 ^ G.len * j = (r.e t : ℕ))
  (hθ : ‖σ (ι θ)‖ < 1) (hzt : r.z t ^ (r.e t : ℕ) = σ (ι θ))
  (hg : 0 ≤ r.g)
  (same : l.Matches r) (hP : ∀ i, Y i ^ 2 ^ G.len = Y' i ^ 2 ^ G.len)
  (hf : ∀ i, Based (f i))
  (H : ∀ i, Bill l.e (some p) σ (ρ (some p) σ) 0 (-10 * wild (some p) (2 ^ G.len)) (f i))
  (hY : ∀ i, τ (σ (P i) * eval σ l.z (radical (2 ^ G.len) (f i) : Puiseux L K)) = Y i)
  {n : ℕ} (ord : Fin n ≃ (parameters V T W hR sel anchor).model.Q) (D : ℕ+)
  (hh : (A.ordinaryBudget U D P hρ hk false l.u₀ l.u l.e l.positive).h (some p) σ ≤ l.g)

open ScalarGates

/-- At the receiver the point sizes are determined by the unperturbed
coefficients. The two ends of the ramp retain their original values. -/
theorem receiverToward_norm :
    let w := A.receiverToward U l r σ τ P f hρ hk hN hν odd Y Y' t₀ t j ht₀ ht hut hj
      hθ hzt hg same hP hf H hY ord D hh
    (∀ i, ν (w.final.start i : ℂ) =
      Marking.magnitudes l σ P (ι θ) (code B true R R k) i) ∧
      ν (w.u₀ : ℂ) = ‖l.z l.u₀ ^ (l.e l.u₀ : ℕ)‖ := by
  let w := A.receiverToward U l r σ τ P f hρ hk hN hν odd Y Y' t₀ t j ht₀ ht hut hj
      hθ hzt hg same hP hf H hY ord D hh
  have roots := A.receiverToward_roots U l r σ τ P f hρ hk hN hν odd Y Y' t₀ t j ht₀ ht hut hj
      hθ hzt hg same hP hf H hY ord D hh
  have ht₁ : w.ρ₁ = l.deep τ := roots.1
  have hr : w.common.r = U.letters (basis_ne q ι σ) (τ.comp σ) Y (l.last τ) t₀ :=
    roots.2.2.1
  have hab : ρ (some p) σ ≤ l.g := by
    have hm : ((↑(2 ^ G.len : ℕ) : ℤ) * l.j) = (l.e l.u₀ : ℤ) := by exact_mod_cast l.hj₀
    have hn : ((↑(2 ^ G.len : ℕ) : ℤ) * l.j) = (l.e l.u : ℤ) := by exact_mod_cast l.hj
    exact rho_le_of_slope (parameters V T W hR sel anchor).model.R hm hn
      (add_nonneg (envelope_nonneg A.physical.rampIndex (A.sharedRates_nonneg hk)
          (U.coeff P) σ)
        (radEnvelope_nonneg A.physical.rampIndex (A.sharedRates_nonneg hk) (some p)
          (2 ^ G.len))) hh
  have h0 : 0 ≤ ρ (some p) σ := fun i => (hρ i).nonneg _ _
  constructor
  · intro i
    change ν (w.final.start i : ℂ) = _
    rw [← w.common.power i, hr]
    refine U.norm_values (basis_ne q ι σ) l σ τ P hν odd (q.unit (σ.comp ι))
      A.coprime Y t₀ ht₀ ?_ i
    intro a
    exact ReceiverSize.point σ l.z τ hN hν (hf a)
      ((H a).mono hab (h0.trans hab) le_rfl le_rfl) l.strict (P a) (hY a)
  · change ν (w.u₀ : ℂ) = _
    rw [← w.h₁, ht₁, l.deep_pow, hν]

end
end SectionConjecture.LogBound.Coding.SmallColumns.Table
