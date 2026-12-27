import SectionConjecture.LogBound.CorrectionSlots.OmitPoints
import SectionConjecture.LogBound.CorrectionSlots.Responses
import SectionConjecture.LogBound.PhysicalRatios.Tables

/-!
# The corrected physical transmission

Pocode 148–193. Read the finite responses on the same shape as
the two changes. The shared entries are kept before specializing
the other two lists, so their jet identities still hold verbatim.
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

/-- The single physical tape for the shared rows and both changes. -/
def physical := A.tape.corrected

theorem physical_coord : A.physical.coord = Equiv.refl (output V) := A.coord

theorem physical_weight (u : IntegerEncodingPolynomial (arity V)) :
    A.physical.weight u = OutputJets.tape V u := by
  rw [PhysicalTape.weight, A.physical_coord]
  change rename id _ = _
  simp

/-- Normalize the finite response of one polynomial on the physical layout. -/
def read (n : ℕ) (z : output V → ℂ) (u : IntegerEncodingPolynomial (arity V)) :=
  (R - 1).factorial * finiteValue (Ambient.coord n z) R (code B true R R k).K
    (V := V) (A.physical.weight u)

theorem read_eq (n : ℕ) (z : output V → ℂ) (u : IntegerEncodingPolynomial (arity V)) :
    A.read n z u =
      (R - 1).factorial * response (letter n z) R (code B true R R k).K u := by
  rw [read, physical_weight, response_jet]

variable {z : output V → ℂ} {n : ℕ}
  (base : Base (multiplier p ⌊ramp B k⌋₊ ^ m) (code B true R R k).H z) (hn : n ≤ R)

include hn in
theorem read_shared (σ : K →+* ℂ) (hz : z (.inl (.inr ())) = σ (ι q.β)) (j) :
    A.read n z (A.physical.shared j) = (base.unit R n).val *
      ((q.a * b.a : ℕ) * onSlots σ z n (payload T W d hR sel v anchor (scale a) E j)) := by
  rw [read_eq]
  exact (A.shared j).2.2 σ z hz base n hn

end
end SectionConjecture.LogBound.Coding.SmallColumns.Table
