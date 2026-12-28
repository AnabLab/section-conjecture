import SectionConjecture.LogBound.PriceChange.FareRoots
import SectionConjecture.LogBound.InitialMotions.InitialPiece
import SectionConjecture.LogBound.InitialMotions.Physical
import SectionConjecture.LogBound.SharedRamp.Values

/-!
# One price across the markings of the pure coordinates

Pojunction 155–164 and trchoice 61–88. The local offset of a
shifted step agrees with the midpoint offset. Hence the pure
price on a table is unchanged by new roots of the same powers,
even when the displacement series changes at the new marking.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.Coding.SmallColumns.Table

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux PeriodBounds Arith
open PadicSchanuel Encoding EncodingParameters OutputJets Groups
open Scales PriceBounds JointPlan.Centres FactorialColumns Equations.Jet
open Components Polynomials Brackets MovingGates.Radial RegisterMatch MarkedWindows
open ShutterMonomials ShutterRoots ShutterPairs ScalarGates FullRows
open PriceChange.TerminalBudget (axes rampPrice)
open scoped Classical

variable {V T W : FI} {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    {p : Nat.Primes} {θ : F} {R h d a m b₀ : ℕ} {ι : F →+* K} {q : Pair V p θ R}
    {b : Polynomials V q.β R} {hR : 1 < R} {sel v : Fin h → V.α} {anchor : Fin h}
    {B : Band} {c k : ℝ} {E : (FixedColumns.equations V T R).α → MvPolynomial V.α K}
    {x : V.α → PowerSeries F} (A : Table ι q b T W d hR sel v anchor a B m c k E x)
    (U : ShutterRoots.Marking (2 ^ b₀) (multiplier p ⌊ramp B k⌋₊ ^ m)
      (code B true R R k) (ι q.β) (ι θ))
    {L : Type} [DecidableEq L] (D : ℕ) (P : V.α → K) (f : V.α → Puiseux L K) {e : L → ℕ+}
    {ρ : (v : Option Nat.Primes) → (K →+* completedAt v) → L → ℝ} {Bρ : L → ℝ}
    (hρ : ∀ i, LocalEstimates.Facet.Rate K (fun v σ => ρ v σ i) (Bρ i))

open InitialMotions

private theorem shifted_same (t : L) {N : ℕ} [NeZero N] {x y : K} (hx : x ≠ 0) (hy : y ≠ 0)
    (u v : Puiseux L K) (hp : x ^ N = y ^ N) :
    (Source.shifted x hx u).fare e D hρ N = (Source.shifted y hy v).fare e D hρ N := by
  refine GrowthBudget.ext rfl ?_ rfl
  have h := congrArg GrowthBudget.b (PriceChange.TerminalBudget.midpoint_of_power
    e N D t (θ := 0) hp)
  exact h

/-- Every marking with the same unrooted coordinates gives the
same fare for each pure step. The choice of time slot is fixed. -/
theorem initial_same (hP : ∀ i, P i ≠ 0) (hβ : ι q.β ≠ 0) (hθ : ι θ ≠ 0)
    (arc : Bool) (l t : L) (j m₀ : ℕ)
    (U' : ShutterRoots.Marking (2 ^ b₀) (multiplier p ⌊ramp B k⌋₊ ^ m)
      (code B true R R k) (ι q.β) (ι θ))
    (P' : V.α → K) (f' : V.α → Puiseux L K) (hP' : ∀ i, P' i ≠ 0)
    (hp : ∀ i, P' i ^ (2 ^ b₀) = P i ^ (2 ^ b₀))
    (i : (parameters V T W hR sel anchor).model.Q) :
    (A.initial U' P' f' hP' hβ hθ arc l t j m₀ i).fare e D hρ (2 ^ b₀) =
      (A.initial U P f hP hβ hθ arc l t j m₀ i).fare e D hρ (2 ^ b₀) := by
  unfold initial
  split
  · rfl
  split
  · rfl
  refine shifted_same D hρ l _ _ _ _ ?_
  exact (A.rampCoeffs_pow U' P' false _ hp i).trans
    (A.rampCoeffs_pow U P false (fun j => P j ^ (2 ^ b₀)) (fun _ => rfl) i).symm

end
end SectionConjecture.LogBound.Coding.SmallColumns.Table
