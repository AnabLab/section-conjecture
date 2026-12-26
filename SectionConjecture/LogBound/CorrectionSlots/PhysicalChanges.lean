import SectionConjecture.LogBound.CorrectionSlots.PhysicalValue

/-!
# Read both changes on the same physical tape

Pocode 148–193. Use the genuine numerator of the first change and
the prescribed quotient of the corresponding equation of the
second change. Both evaluations keep the common normalization.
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

variable {z : output V → ℂ} {n : ℕ}
  (σ : F →ₐ[ℚ] ℂ) (hz : z (.inl (.inr ())) = σ q.β)
  (base : Base (multiplier p ⌊ramp B k⌋₊ ^ m) (code B true R R k).H z) (hn : n ≤ R)

include hz hn

theorem read_first (j) :
    let u := A.read n z (A.physical.first j)
    (z (.inr 4) = 2 → u = 0) ∧
    (z (.inr 4) = 1 → u = (base.unit R n).val *
      ((q.a * b.a : ℕ) * value σ z n (bracket V.α (arc (R := R) a x j) ⌊ramp B k⌋₊))) := by
  rw [read_eq]
  exact first_response q b σ hz base hn hR.le (A.first j)

theorem read_second (j) :
    let u := A.read n z (A.physical.second j)
    (z (.inr 4) = 1 + σ θ - z (.inr 0) → u = 0) ∧
    (z (.inr 4) = 1 → u = (base.unit R n).val *
      (-((letter n z .t - algebraMap ℂ (Ambient.Space ℂ (output V) n) (σ θ)) ^ (2 * R - 1)) *
        ((q.a * b.a : ℕ) * value σ z n (bracket V.α (A.quotient j) ⌊ramp B k⌋₊)))) := by
  rw [read_eq]
  exact second_response q b σ hz base hn (A.second j)

end
end SectionConjecture.LogBound.Coding.SmallColumns.Table
