import SectionConjecture.LogBound.CorrectionSlots.PhysicalChanges
import SectionConjecture.LogBound.CorrectionSlots.PhysicalSupport

/-!
# Coefficient bounds for the same physical table

Pocode 148–193. The specialization of point slots to one and
the collection into the final physical list are both contractions
for the sum of absolute coefficients.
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

open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

theorem norm_weight (u : IntegerEncodingPolynomial (arity V)) :
    ‖A.physical.weight u‖ ≤ ‖u‖ := by
  rw [A.physical_weight]
  exact tape_bound u

theorem norm_shared (j) :
    ‖A.physical.weight (A.physical.shared j)‖ ≤ k ^ (5 + code.feeDegree (arity V) R) :=
  (A.norm_weight _).trans (A.shared j).1

theorem norm_first (j) :
    ‖A.physical.weight (A.physical.first j)‖ ≤ k ^ (5 + code.feeDegree (arity V) R) :=
  (A.norm_weight _).trans ((collapse_norm (pointLetters V) (A.tape.first j)).trans (A.first j).1)

theorem norm_second (j) :
    ‖A.physical.weight (A.physical.second j)‖ ≤ k ^ (5 + code.feeDegree (arity V) R) :=
  (A.norm_weight _).trans ((collapse_norm (pointLetters V) (A.tape.second j)).trans (A.second j).1)

end
end SectionConjecture.LogBound.Coding.SmallColumns.Table
