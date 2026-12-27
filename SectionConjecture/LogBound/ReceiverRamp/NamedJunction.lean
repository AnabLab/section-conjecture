import SectionConjecture.LogBound.ReceiverRamp.Identify
import SectionConjecture.LogBound.ReceiverRamp.MarkedSlots

/-!
# Read the two nominated markings at the receiver

Trmark 386–405 and Proof-OrdinaryRun §9.2. Take the point roots from
a common and an arc section over the same values, and require their
generators to agree with the one used for the stationary terms. Run
the actual receiver and identify both ends of the shared calculation.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.Coding.SmallColumns.Table

noncomputable section

open Filter Real Scales PriceBounds JointPlan.Centres FactorialColumns
open OAI.NumberTheory.Transcendence Groups PadicSchanuel Encoding EncodingParameters
open OutputJets Components Polynomials Brackets MovingGates.Radial Arith PeriodBounds
open TorusCharts.LevelMarkings RegisterMatch MarkedWindows MvPolynomial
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
  (t₀ : ℂˣ) (t : M) (j : ℕ)
  (ht₀ : τ (σ U.time) = t₀)
  (ht : r.z t ≠ 0) (hut : r.u ≠ t) (hj : 2 ^ G.len * j = (r.e t : ℕ))
  (hθ : ‖σ (ι θ)‖ < 1) (hzt : r.z t ^ (r.e t : ℕ) = σ (ι θ))
  (hg : 0 ≤ r.g)
  (same : l.Matches r)
  {R₀ J : Type} [CommRing R₀] {Al : J → Type} [∀ j, CommRing (Al j)] [∀ j, Algebra R₀ (Al j)]
  {x₀ x₁ : R₀ →+* ℂ} {y : V.α → ℂˣ} {n₀ : ℕ}
  (s₀ : TorusActions.RootNames Al x₀ y n₀) (s₁ : TorusActions.RootNames Al x₁ y n₀)
  (hl : G.len ≤ n₀) (f₀ : Frames Al x₀) (f₁ : Frames Al x₁)

local notation "E₀" => s₀.atLevel hl f₀
local notation "E₁" => s₁.atLevel hl f₁

/-- Read the receiver endpoints from the named generators and point roots. -/
theorem receiverToward_named (hf : ∀ i, Based (f i))
    (H : ∀ i, Bill l.e (some p) σ (ρ (some p) σ) 0 (-10 * wild (some p) (2 ^ G.len)) (f i))
    (hY : ∀ i, τ (σ (P i) * eval σ l.z (radical (2 ^ G.len) (f i) : Puiseux L K)) = (E₀).r i)
    {n : ℕ} (ord : Fin n ≃ (parameters V T W hR sel anchor).model.Q) (D : ℕ+)
    (hh : (A.ordinaryBudget U D P hρ hk false l.u₀ l.u l.e l.positive).h (some p) σ ≤ l.g)
    (J₀ : FI) (h₀ : ((E₀).ζ : ℂ) = τ (σ U.ζ))
    (h₁ : ((E₁).ζ : ℂ) = τ (σ U.ζ)) :
    let hP := fun i => ((E₀).power i).trans ((E₁).power i).symm
    let w := A.receiverToward U l r σ τ P f hρ hk hN hν odd (E₀).r (E₁).r t₀ t j ht₀ ht hut hj
      hθ hzt hg same hP hf H hY ord D hh
    let a := w.run.shared J₀
    let ψ := τ.comp σ
    let hβ := basis_ne q ι σ
    let he := U.same_values hβ ψ hP (l.last_eq r τ same)
      (U.same_time (e := r.e) σ τ ht₀ ht hj hzt)
    a.common = U.withSlots hβ ψ (E₀) (l.last τ) t₀ he ∧
    a.final.reference.left = U.withSlots hβ ψ (E₁) (r.last τ) (slotRoot r.z τ t ht j) rfl := by
  intro hP w a ψ hβ he
  constructor
  · apply U.withSlots_eq
    · exact Units.ext h₀.symm
    · intro
      rfl
    · intro i; fin_cases i <;> rfl
    · rfl
    · rfl
    · rfl
  · apply U.withSlots_eq
    · exact Units.ext h₁.symm
    · intro
      rfl
    · intro i; fin_cases i <;> rfl
    · rfl
    · rfl
    · rfl

end
end SectionConjecture.LogBound.Coding.SmallColumns.Table
