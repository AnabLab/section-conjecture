import SectionConjecture.LogBound.CorrectionSlots.PhysicalValue

/-!
# The physical correction monomials

Pocode 148–193 and Proof-ScalarJunction. Ramp degree remains positive
on both complete lists. At either shutter step there are no exponents
on the point coordinates. This includes the selected entries of the
layout.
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

/-- The point slots are still in their original order. -/
theorem point_position (i : V.α) :
    A.tape.pointIndex i = Sum.inl (Sum.inl i) := by
  rw [PhysicalTape.pointIndex, A.coord]
  rfl

theorem physical_ratios (s : Bool)
    (u : Shape.active S₀ (A.physical.step s) A.physical.rampIndex)
    (j : output V) (hj : j ≠ A.physical.rampIndex) :
    (u.val j : ℝ) ≤ u.val A.physical.rampIndex * A.rates s j :=
  A.bounds.corrected.ratios s u j hj

theorem shutter_ratios (s : Bool) (u : Shape.active S₀ (A.physical.step s) A.physical.i) :
    0 < u.val A.physical.rampIndex ∧
    u.val A.physical.rampIndex ≤ ⌈k ^ (4 * B.upper)⌉₊ ∧
    ∀ j : output V, (u.val j : ℝ) ≤ u.val A.physical.rampIndex * A.rates s j :=
  A.tape.correction_degree A.bounds s u

theorem no_point (s : Bool) (u : Shape.active S₀ (A.physical.step s) A.physical.i)
    (i : V.α) : u.val (.inl (.inl i)) = 0 := by
  rw [← A.point_position]
  exact A.tape.omit_points s u i

theorem no_selected (s : Bool) (u : Shape.active S₀ (A.physical.step s) A.physical.i)
    (i : Fin h ⊕ Request h d) : u.val (Shape.sel S₀ i) = 0 :=
  A.no_point s u (sel (PolynomialCopies.fold anchor (Request h d) i))

end
end SectionConjecture.LogBound.Coding.SmallColumns.Table
