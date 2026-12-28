import SectionConjecture.LogBound.CorrectionSlots.Norms

/-!
# Coefficient cost of the two complete physical tapes

An equation column can receive both a shared term and a correction.
The remaining slots contain at most one term. In particular, packing
the polynomial copies incurs no cost for the unused derivative axes.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.MarkedWindows.PhysicalTape

open OAI.NumberTheory.Transcendence Groups PadicSchanuel.Polylogarithm
open RegisterMatch FinalReturns
open scoped Classical MvPolynomialNorm

variable {V : FI} {z : Parameters} {I : Type} [Fintype I] [DecidableEq I]
    (T : PhysicalTape V z I)

/-- A common norm bound for the three source lists costs at most twice
as much on any one entry of either corrected table. -/
theorem norm_step {P : ℝ}
    (shared : ∀ j, ‖T.weight (T.shared j)‖ ≤ P)
    (first : ∀ j, ‖T.weight (T.first j)‖ ≤ P)
    (second : ∀ j, ‖T.weight (T.second j)‖ ≤ P)
    (step o : Bool) (i : (z.layout I).shape.In) : ‖T.step step o i‖ ≤ 2 * P := by
  have hP : 0 ≤ P := (norm_nonneg _).trans (shared (.inr (.inr none)))
  have one : P ≤ 2 * P := by rw [two_mul]; exact le_add_of_nonneg_right hP
  have zero : ‖(0 : MonomialWeights z.model.Q)‖ ≤ 2 * P := by
    rw [norm_zero]
    exact hP.trans one
  rcases i with (j | ⟨b, u⟩) | l
  · cases o
    · rw [T.equation, two_mul P]
      refine (norm_add_le _ _).trans (add_le_add (shared _) ?_)
      cases step
      · simpa using hP
      · exact second j
    · have hz : T.step step true (.inl (.inl j)) = 0 := by
        change T.base step true (.inl j) + 0 = 0
        cases step <;> simp [base, q, address, added]
      rw [hz]
      exact zero
  · rw [T.row]
    split
    · rcases u with _ | j | j
      · exact (shared (.inr (.inr none))).trans one
      · exact (shared (.inr (.inr (some j)))).trans one
      · exact (first j).trans one
    · exact zero
  · by_cases hit : ∃ j : I, PolynomialCopies.axis (Y := z.model.Y) z.model.d j = l
    · obtain ⟨j, rfl⟩ := hit
      rw [T.polynomial]
      cases o
      · exact (shared (.inr (.inl j))).trans one
      · exact zero
    · have hz : T.step step o (.inr l) = 0 :=
        PolynomialCopies.inactive z.model (z.layout I).positive (z.layout I).anchor
          (T.base step + correction (z.layout I) T.r) T.w o l hit
      rw [hz]
      exact zero

end SectionConjecture.LogBound.MarkedWindows.PhysicalTape

namespace SectionConjecture.LogBound.Coding.SmallColumns.Table

open Scales JointPlan.Centres FactorialColumns OutputJets Components
open OAI.NumberTheory.Transcendence Groups PadicSchanuel Encoding EncodingParameters
open RegisterMatch MvPolynomial
open scoped Classical MvPolynomialNorm

variable {K F : Type} [Field K] [Field F] [NumberField F] {V : FI}
  {θ : F} {p : Nat.Primes} {R h : ℕ} {ι : F →+* K} {q : Pair V p θ R}
  {b : Polynomials V q.β R} {T W : FI} {d : ℕ} {hR : 1 < R}
  {sel v : Fin h → V.α} {anchor : Fin h} {a : ℕ} {B : Band} {m : ℕ} {c k : ℝ}
  {E : (FixedColumns.equations V T R).α → MvPolynomial V.α K}
  {x : V.α → PowerSeries F}
  (A : Table ι q b T W d hR sel v anchor a B m c k E x)

/-- The bound on the packed weights is independent of both lists of
columns and both shutter settings. -/
theorem norm_step (step o : Bool)
    (i : ((parameters V T W hR sel anchor).layout (Request h d)).shape.In) :
    ‖A.physical.step step o i‖ ≤ 2 * k ^ (5 + code.feeDegree (arity V) R) :=
  A.physical.norm_step A.norm_shared A.norm_first A.norm_second step o i

end SectionConjecture.LogBound.Coding.SmallColumns.Table
