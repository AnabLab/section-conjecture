import SectionConjecture.LogBound.InitialMotions.InitialBounds
import SectionConjecture.LogBound.InitialMotions.SameInitial
import SectionConjecture.LogBound.PriceChange.PrefixFare
import SectionConjecture.LogBound.PriceChange.RoleRamp
import SectionConjecture.LogBound.SharedRamp.AxisRamp

/-!
# The terminal prefix on the leading H list

Trchoice 61–107 and trcal 194–258. The same coordinate fares work at
every root marking. Count the full coordinate set once in the offset.
On the clock, normalize the pure steps by one. The ramp uses just
the displacement there.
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


open PriceChange.TerminalBudget
open scoped BigOperators

variable [Fintype L]

local notation "S₀" => RegisterMatch.Layout.shape
  (Parameters.layout (parameters V T W hR sel anchor) (Request h d))

include f in
set_option maxHeartbeats 400000 in
/-- Pool all initial steps at their original powers, with the same
bound even when the displacement and root marking change. -/
theorem arc_prefix (hP : ∀ i, P i ≠ 0) (hβ : ι q.β ≠ 0) (hθ : ι θ ≠ 0)
    (l t : L) (j m₀ : ℕ)
    (hl : 2 ^ b₀ * j = (e l : ℕ)) (ht : 2 ^ b₀ * m₀ = (e t : ℕ))
    (hk : 2 ≤ k) (hn : Real.log (2 ^ b₀ : ℕ) ≤ k)
    (hdl : Real.log (e l : ℕ) ≤ k) (hdt : Real.log (e t : ℕ) ≤ k)
    (hp : ∀ i, Arith.height ((U.coeff P i) ^ (2 ^ b₀)) ≤ k)
    {H M motion : ℝ} (hH : 1 ≤ H) (hm : 0 ≤ M)
    (hB : 0 ≤ Bρ) (hcost : ∑ z, Bρ z ≤ motion) :
    ∃ regular : GrowthBudget K e,
      (∀ (U' : ShutterRoots.Marking (2 ^ b₀) (multiplier p ⌊ramp B k⌋₊ ^ m)
        (code B true R R k) (ι q.β) (ι θ))
        (P' : V.α → K) (f' : V.α → Puiseux L K) (hP' : ∀ i, P' i ≠ 0),
        (∀ i, P' i ^ (2 ^ b₀) = P i ^ (2 ^ b₀)) → ∀ i,
        (A.initial U' P' f' hP' hβ hθ true l t j m₀ i).fare e D hρ (2 ^ b₀) ≤ regular) ∧
      regular.m ≤ axes e l t (1 + 3 * D) ∧
      regular.offset ≤ 70 * (Fintype.card (S₀).Q + 1 : ℝ) * ((1 + (D : ℝ)) * k) ∧
      ∀ z, (regular.slope z + 1) / (if z = t then 1 else H) ≤
        7 + 8 * ((S₀).R : ℝ) * (1 + M) + 2 * Fintype.card (S₀).Q * (4 + (R : ℝ)) + motion := by
  let w := fun i => (A.initial U P f hP hβ hθ true l t j m₀ i).fare e D hρ (2 ^ b₀)
  have lim := A.initial_bounds U D P f hρ hP hβ hθ true l t j m₀ hl (fun _ => ht)
    hk hn hdl (fun _ => hdt) hp
  obtain ⟨axes₀, slope, offset⟩ := prefix_fare w hρ l t D hk
    (fun i => (lim i).1) (fun i => (lim i).2.1) (fun i => (lim i).2.2)
  refine ⟨Finset.univ.sup w, ?_, axes₀, offset, ?_⟩
  · intro U' P' f' hP' hp' i
    rw [A.initial_same U D P f hρ hP hβ hθ true l t j m₀ U' P' f' hP' hp' i]
    exact Finset.le_sup (f := w) (Finset.mem_univ i)
  · intro z
    have h₁ : 1 ≤ (if z = t then 1 else H) := by split <;> first | exact hH | exact le_rfl
    have hz : Bρ z ≤ motion :=
      (Finset.single_le_sum (f := Bρ) (fun i _ => hB i) (Finset.mem_univ z)).trans hcost
    refine (div_le_self (add_nonneg ((Finset.univ.sup w).slope_nonneg z) zero_le_one) h₁).trans ?_
    have ha : 0 ≤ 8 * ((S₀).R : ℝ) * (1 + M) := by positivity
    have hb : 0 ≤ 2 * (Fintype.card (S₀).Q : ℝ) * (4 + (R : ℝ)) := by positivity
    linarith only [ha, hb, slope z, hz]

/-- Charge the clock and the other ramp axes at the same displacement
rate as the initial steps. -/
theorem arc_slopes (hk : 0 ≤ k) {j : ℕ} (hj : 0 < (j : ℤ)) {l r : L} (t : L)
    (hl : 2 ^ b₀ * j = (e l : ℕ)) (hr : 2 ^ b₀ * j = (e r : ℕ)) (tl : t ≠ l) (tr : t ≠ r)
    (y : V.α → K) (hy : ∀ i, P i ^ (2 ^ b₀) = y i)
    {H M motion : ℝ} (hH : 1 ≤ H) (hm : 0 ≤ motion)
    (order : Real.log (2 ^ b₀ : ℕ) ≤ M * H)
    (hcost : ∑ z, Bρ z ≤ motion)
    (coord : ∀ i, PhysicalRatios.common V B k R i *
        (2 * Arith.height (rampValues (ι q.β) (ι θ) (multiplier p ⌊ramp B k⌋₊ ^ m)
          (code B true R R k) true y i) + 1) ≤ (4 + R : ℝ) * H) :
    let u := A.ordinaryBudget U D P hρ hk true l r e hj
    u.slope t ≤ Bρ t ∧ ∀ z, (u.slope z + 1) / H ≤
      7 + 8 * ((S₀).R : ℝ) * (1 + M) + 2 * Fintype.card (S₀).Q * (4 + (R : ℝ)) + motion := by
  refine ⟨A.ordinaryBudget_off U D P hρ hk true l r hj t tl tr, fun z => ?_⟩
  exact A.ordinaryBudget_axis U D P hρ hk true hj hl hr y hy hH (by positivity)
    order (hcost.trans (le_mul_of_one_le_right hm hH)) coord z

end
end SectionConjecture.LogBound.Coding.SmallColumns.Table
