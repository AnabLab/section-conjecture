import SectionConjecture.LogBound.PhysicalRatios.Witness
import SectionConjecture.LogBound.PhysicalRatios.Encoding
import SectionConjecture.LogBound.PhysicalRatios.Active

/-!
# The two ramp bounds for the interpolated arc

Pocode 148–193. The constants in both majorants use the fixed
switches and the price of the table. Neither the terms of the
quotient series nor the degree of the equations enter them.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.Coding.SmallColumns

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

namespace Table

open PhysicalRatios
variable (t : Table ι q b T W d hR sel v anchor a B m c k E x)

theorem bounds :
    t.tape.Bounds B k (common V B k R)
      (extra V B k c R (PhysicalRatios.degree (V := V) R (-1)))
      (extra V B k c R (PhysicalRatios.degree (V := V) R (difference q.fixed))) :=
  ⟨fun j => PhysicalRatios.shared (t.shared j), fun j => motion (t.first j),
    fun j => motion (t.second j)⟩

/-- Rates for either step, in the order of the shape coordinates. -/
def rates (s : Bool) : (parameters V T W hR sel anchor).model.Q → ℝ :=
  t.tape.rates (PhysicalTape.combined (common V B k R)
    (extra V B k c R (PhysicalRatios.degree (V := V) R (-1)))
    (extra V B k c R (PhysicalRatios.degree (V := V) R (difference q.fixed))) s)

theorem nonneg (hk : 0 ≤ k) (s : Bool) : 0 ≤ t.rates s := by
  intro j
  exact (nonneg_common V B R hk (t.tape.coord.symm j)).trans
    (le_sup_of_le_left le_sup_left)

theorem ratios (s : Bool)
    (u : ((parameters V T W hR sel anchor).layout (Request h d)).shape.active
      (t.tape.step s) t.tape.rampIndex)
    (j : (parameters V T W hR sel anchor).model.Q) (hj : j ≠ t.tape.rampIndex) :
    (u.val j : ℝ) ≤ u.val t.tape.rampIndex * t.rates s j :=
  t.bounds.ratios s u j hj

end Table

end
end SectionConjecture.LogBound.Coding.SmallColumns
