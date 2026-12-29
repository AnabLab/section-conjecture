import SectionConjecture.LogBound.ShutterPairs.OffsetsPaid
import SectionConjecture.LogBound.ShutterPairs.Receiver

/-!
# A common budget for both shutter changes

Pocode 148–193. Install the two offsets and the time and ramp slopes
with the actual prices of the full physical tape.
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
variable {L : Type} [DecidableEq L] (X : Fin 4 → K) (u t : L)
  [NumberField K] (hk : 0 ≤ k) (e : L → ℕ+) (b₀ D₁ D₂ : ℕ) (c₂ ρ : K)
open ScalarGates ShutterPairs

/-- The common budget for the two steps before merging. There is no
pole, and only the time and ramp axes are charged. -/
def shutterBudget : GrowthBudget K e where
  m := 0
  b v σ := offset (A.shutterType false) D₁ (2 ^ b₀) (ι θ) v σ +
    offset (A.shutterType true) D₂ (2 ^ b₀) (ι θ) v σ
  h v σ l := if l = t then 10 * wild v (2 ^ b₀) + |log ‖σ (1 + ι θ)‖| else
    if l = u then A.shutterSlope X (2 ^ b₀) (S₀).R c₂ ρ v σ else 0
  m_nonneg := le_rfl
  b_nonneg v σ := add_nonneg
    ((rate_offset (A.shutterType false) D₁ (2 ^ b₀) (ι θ)).nonneg v σ)
    ((rate_offset (A.shutterType true) D₂ (2 ^ b₀) (ι θ)).nonneg v σ)
  h_nonneg v σ l := by
    simp only [Pi.zero_apply]
    split
    · exact (rate_pureMidSlope K _ _).nonneg v σ
    split
    · exact (A.rate_shutterSlope X hk _ _ _ _).nonneg v σ
    · exact le_rfl
  b_summable := ((rate_offset (A.shutterType false) D₁ (2 ^ b₀) (ι θ)).add
    (rate_offset (A.shutterType true) D₂ (2 ^ b₀) (ι θ))).summable
  h_summable l := by
    by_cases hl : l = t
    · simpa only [ite_eq_left hl] using (rate_pureMidSlope K (2 ^ b₀) (ι θ)).summable
    by_cases hu : l = u
    · simpa only [ite_eq_right hl, ite_eq_left hu] using
        (A.rate_shutterSlope X hk (2 ^ b₀) (S₀).R c₂ ρ).summable
    · simp [hl, hu]

theorem shutter_paid {c₂ ρ : K} (h₂ : c₂ ^ (2 ^ b₀) = 2) (hρ : ρ ^ (2 ^ b₀) = 1 + ι θ) :
    Pays (S := S₀) A.physical.step A.physical.i D₁ D₂ (2 ^ b₀) c₂ ρ
      (A.shutterBudget X u t hk e b₀ D₁ D₂ c₂ ρ) :=
  Pays.of_offset h₂ hρ
    (fun v σ => le_add_of_nonneg_right
      ((rate_offset (A.shutterType true) D₂ (2 ^ b₀) (ι θ)).nonneg v σ))
    (fun v σ => le_add_of_nonneg_left
      ((rate_offset (A.shutterType false) D₁ (2 ^ b₀) (ι θ)).nonneg v σ))

theorem shutterBudget_zero (σ : K →+* completedAt (some p))
    (hX : ShutterMonomials.Roots (2 ^ b₀) (multiplier p ⌊ramp B k⌋₊ ^ m)
      (code B true R R k) (ι q.β) X)
    (hN : ¬ p.val ∣ 2 ^ b₀) (h₂ : c₂ ^ (2 ^ b₀) = 2) (hρ : ρ ^ (2 ^ b₀) = 1 + ι θ)
    (hc : ‖σ c₂‖ = 1) (hr : ‖σ ρ‖ = 1) :
    let s := A.shutterBudget X u t hk e b₀ D₁ D₂ c₂ ρ
    s.b (some p) σ = 0 ∧ s.h (some p) σ = 0 := by
  have h2 : ‖σ 2‖ = 1 := by rw [← h₂, map_pow, norm_pow, hc, one_pow]
  have h1 : ‖σ (1 + ι θ)‖ = 1 := by rw [← hρ, map_pow, norm_pow, hr, one_pow]
  refine ⟨?_, ?_⟩
  · exact (congrArg₂ (· + ·) (offset_zero _ _ hN h2 h1)
      (offset_zero _ _ hN h2 h1)).trans (zero_add _)
  · funext l
    simp only [shutterBudget, LocalEstimates.Facet.wild_coprime hN, h1, log_one, abs_zero,
      mul_zero, add_zero, A.shutterSlope_zero X σ hX hN (S₀).R hc hr, ite_self, Pi.zero_apply]

end
end SectionConjecture.LogBound.Coding.SmallColumns.Table
