import SectionConjecture.LogBound.ShutterMonomials.ActiveValue
import SectionConjecture.LogBound.ShutterMonomials.Integral

/-!
# Both physical corrections use integral fixed roots

Pocode 148–193 and Proof-UniversalPrices §3. The selected basis
is a unit and the actual clearing denominator is prime to p.
No condition on the factorial or its inverse enters the shutter
calculation.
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

variable [CharZero K] [Fintype L]
    (σ : K →+* completedAt (some p))
    (hX : ShutterMonomials.Roots N (multiplier p ⌊ramp B k⌋₊ ^ m)
      (code B true R R k) (ι q.β) X)

include A hX in
theorem constants_integral (hN : N ≠ 0) : ∀ i, ‖σ (X i)‖ ≤ 1 :=
  hX.integral hN σ (q.unit (σ.comp ι)) A.positive A.coprime

variable (s : Bool) (w : A.shutterType s) {h₀ : L → ℝ}

include hX in
/-- The bill to install in either half of the physical composite
at the selected prime, and the sign of its constant. -/
theorem local_shutter (hut : u ≠ t) (hj : N * j = (e u : ℕ)) (hh : 0 ≤ h₀) :
    let b₀ := rampDeg e u (axes (V := V) u t j m₀ w.val) * (0 - h₀ u)
    Bill e (some p) σ h₀ 0 b₀ (A.shutterSeries X s w u t j m₀) ∧ b₀ ≤ 0 := by
  have hpos : 0 < N * j := hj.symm ▸ (e u).pos
  have hN := Nat.pos_of_mul_pos_right hpos
  refine ⟨A.shutter_integral X s w σ hut hj hh
    (A.constants_integral X σ hX hN.ne'), ?_⟩
  exact mul_nonpos_of_nonneg_of_nonpos
    ((by positivity : (0 : ℝ) ≤ 1 / N).trans (A.shutter_lower s w hut hj))
    (sub_nonpos.mpr (hh u))

end
end SectionConjecture.LogBound.Coding.SmallColumns.Table
