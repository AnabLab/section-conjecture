import SectionConjecture.LogBound.ShutterMonomials.AtPrime

/-!
# One priced ramp slope for both lists of shutter monomials

Proof-UniversalPrices §3. Use the maximum rates of the two
steps before choosing a change. The cost of this slope is a
constant term in the depth, independent of the cloud cutoff.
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
variable {L : Type} [DecidableEq L] (X : Fin 4 → K) {u t : L} {j m₀ N : ℕ} {e : L → ℕ+}

open LocalEstimates.Facet (Rate)
open ScalarGates

/-- The shutter degree per unit fractional ramp degree. -/
def coverPrice (N : ℕ) : ℝ := N * A.rates true (.inr 4)

/-- A single ramp slope for the two active lists. -/
def shutterSlope (N d₀ : ℕ) (c₂ ρ : K) (v₀ : Option Nat.Primes)
    (σ : K →+* completedAt v₀) : ℝ :=
  rampSlope v₀ N d₀ (1 / N) (A.coverPrice N)
    (positiveEnvelope (prices N (A.rates true)) X σ) (arcCentreBound N c₂ ρ v₀ σ)

theorem rate_shutterSlope [NumberField K] (hk : 0 ≤ k) (N d₀ : ℕ) [NeZero N] (c₂ ρ : K) :
    Rate K (A.shutterSlope X N d₀ c₂ ρ)
      ((1 / (N : ℝ))⁻¹ * ((2 / N) * 1 + (4 * d₀ / N) * (1 + Real.log N)) +
        ∑ i, prices N (A.rates true) i * (2 * height (X i)) +
        A.coverPrice N * (2 * height c₂ + 2 * height ρ + 2 / N * 1)) :=
  rate_positiveRamp X N d₀
    (one_div_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))))
    (mul_nonneg (Nat.cast_nonneg _) (A.nonneg hk true (.inr 4)))
    (prices_nonneg (A.nonneg hk true)) c₂ ρ

variable (s : Bool) (w : A.shutterType s)

theorem root_price (hut : u ≠ t) (hj : N * j = (e u : ℕ))
    {v₀ : Option Nat.Primes} (σ : K →+* completedAt v₀)
    {d₀ : ℕ} {c₂ ρ : K} {bc H : ℝ}
    (hbc : bc + infinity v₀ / N ≤ arcCentreBound N c₂ ρ v₀ σ)
    (hs : A.shutterSlope X N d₀ c₂ ρ v₀ σ ≤ H) :
    rampDeg e u (axes (V := V) u t j m₀ w.val) *
        (positiveEnvelope (prices N (A.rates true)) X σ - H) +
      w.val A.physical.i * (bc + infinity v₀ / N) ≤ rootCost v₀ N d₀ := by
  have hpos : 0 < N * j := hj.symm ▸ (e u).pos
  have hN := Nat.pos_of_mul_pos_right hpos
  have hg := A.shutter_degree (m₀ := m₀) s w hut hj
  rw [mul_comm (rampDeg _ _ _)] at hg
  exact rootCost_ge_of_rampSlope (by positivity : 0 < 1 / (N : ℝ))
    (A.shutter_lower s w hut hj) hg hbc (arcCentreBound_nonneg ..) hs

theorem shutterSlope_zero [CharZero K] (σ : K →+* completedAt (some p))
    (hX : ShutterMonomials.Roots N (multiplier p ⌊ramp B k⌋₊ ^ m)
      (code B true R R k) (ι q.β) X)
    (hN : ¬ p.val ∣ N) (d₀ : ℕ) {c₂ ρ : K} (hc : ‖σ c₂‖ = 1) (hr : ‖σ ρ‖ = 1) :
    A.shutterSlope X N d₀ c₂ ρ (some p) σ = 0 :=
  positiveRamp_zero X hN d₀ _ _ _ σ
    (A.constants_integral X σ hX (fun he => hN (he ▸ dvd_zero _))) hc hr

end
end SectionConjecture.LogBound.Coding.SmallColumns.Table
