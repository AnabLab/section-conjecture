import SectionConjecture.LogBound.SharedRamp.Storage

/-!
# The arc ramp at the receiver

Proof-OrdinaryRun §6.2. Evaluate with the physical roots and
the slopes charged in the storage proof.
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
  {u₀ u t : L} {j m₀ : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ]
  (pc : LabelAction
    (RegisterMatch.Layout.shape
      (Parameters.layout (parameters V T W hR sel anchor) (Request h d))) b₀ Λ)
  (D : ℕ)
  (P : V.α → K) (f : V.α → Puiseux L K) {e : L → ℕ+}
  [NumberField K]
  {ρ : (v : Option Nat.Primes) → (K →+* completedAt v) → L → ℝ} {Rρ : L → ℝ}
  (hρ : ∀ i, LocalEstimates.Facet.Rate K (fun v σ => ρ v σ i) (Rρ i))
open LocalWeights LocalWeights.UltrametricAbsoluteValue

variable [HasFullValueGroup] {g : L → ℝ}
  (σ : K →+* completedAt (some p)) (z : L → completedAt (some p))
  (τ : completedAt (some p) →+* ℂ)

/-- At the tame receiver the ordinary arc gate evaluates to
the relative port of the marked route. -/
theorem eval_arcRamp (hk : 0 ≤ k) (hj : 0 < (j : ℤ))
    (hj₀ : 2 ^ b₀ * j = (e u₀ : ℕ)) (hj₁ : 2 ^ b₀ * j = (e u : ℕ))
    (hN : ¬ p.val ∣ 2 ^ b₀) (hν : ∀ x, ν (τ x) = ‖x‖)
    (hf : ∀ i, Based (f i)) (hf₀ : ∀ i, f i ∈ freeOf u₀) (hf₁ : ∀ i, f i ∈ freeOf u)
    (H : ∀ i, Bill e (some p) σ (ρ (some p) σ) 0 (-10 * wild (some p) (2 ^ b₀)) (f i))
    (hh : (A.ordinaryBudget U D P hρ hk true u₀ u e hj).h (some p) σ ≤ g)
    (hz : ∀ i, ‖z i‖ < rad e g i) (hu₀ : z u₀ ≠ 0) (hu : z u ≠ 0)
    (ht : z t ≠ 0) (ht₀ : t ≠ u₀) (htu : t ≠ u)
    (Y : V.α → ℂˣ)
    (hY : ∀ i, τ (σ (P i) * eval σ z (radical (2 ^ b₀) (f i) : Puiseux L K)) = Y i) :
    let W := A.rampRoute U (basis_ne q ι σ) (τ.comp σ) Y
      (slotRoot z τ u₀ hu₀ j) (slotRoot z τ u hu j) (slotRoot z τ t ht m₀)
    ((evalM σ z (A.arcRamp U pc D P f e u₀ u t j m₀).val).map τ).reindex
      (Equiv.prodComm Λ (Fin D)) (Equiv.prodComm Λ (Fin D)) =
      (W.relPort pc ν A.physical.commonCode D W.left W.right :
        Matrix (Fin D × Λ) (Fin D × Λ) ℂ) := by
  let W := A.rampRoute U (basis_ne q ι σ) (τ.comp σ) Y
    (slotRoot z τ u₀ hu₀ j) (slotRoot z τ u hu j) (slotRoot z τ t ht m₀)
  have hm : ((↑(2 ^ b₀ : ℕ) : ℤ) * j) = (e u₀ : ℤ) := by exact_mod_cast hj₀
  have hn : ((↑(2 ^ b₀ : ℕ) : ℤ) * j) = (e u : ℤ) := by exact_mod_cast hj₁
  obtain ⟨hζ, hra, hrb, hrt, hrj⟩ := A.aligned U σ z τ (j := j) (m₀ := m₀)
    j hu₀ hu ht P f Y hY
  exact mixedGate_eq_relPort τ pc (σ := σ) (z := z) (c := A.physical.commonCode)
    (x := U.coeff P) (f := ShutterRoots.Marking.perturb (V := V) f)
    (LocalEstimates.Facet.wild_coprime hN) hν ultrametric D W U.primitive (S₀).R hm hn
    A.physical.time_ne_ramp ht₀ htu (Int.natCast_nonneg m₀)
    (fun i _ _ => ShutterRoots.Marking.based_perturb f hf i)
    (fun i _ _ => ShutterRoots.Marking.free_perturb f hf₀ i)
    (fun i _ _ => ShutterRoots.Marking.free_perturb f hf₁ i)
    (A.sharedRates_nonneg hk) A.shared_ratios (fun i => (hρ i).nonneg _ _)
    (fun i _ _ => ShutterRoots.Marking.bill_perturb f H i) hh hz hu₀ hu hζ hra hrb hrt hrj

end
end SectionConjecture.LogBound.Coding.SmallColumns.Table
