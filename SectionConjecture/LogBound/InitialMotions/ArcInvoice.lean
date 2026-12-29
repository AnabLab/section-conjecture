import SectionConjecture.LogBound.InitialMotions.ArcPrefix
import SectionConjecture.LogBound.TorusLevels.LastInvoice

/-!
# The leading invoice of the marked H table

Trcal 194–258 and trchoice 34–107. The active frame and the root order
are fixed before choosing any Taylor order. The same regular price
works for every root marking with the prescribed unrooted values.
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
    {L : Type} [DecidableEq L] (P : V.α → K) (f : V.α → Puiseux L K) {e : L → ℕ+}
    {ρ : (v : Option Nat.Primes) → (K →+* completedAt v) → L → ℝ} {Bρ : L → ℝ}
    (hρ : ∀ i, LocalEstimates.Facet.Rate K (fun v σ => ρ v σ i) (Bρ i))

open InitialMotions


open PriceChange.TerminalBudget
open scoped BigOperators

variable [Fintype L]

local notation "S₀" => RegisterMatch.Layout.shape
  (Parameters.layout (parameters V T W hR sel anchor) (Request h d))

open OAI.AlgebraicGeometry.ZilberPink
open HodgeBounds CostedLists
open MarkedSystems PuiseuxBounds MovingGates Transport Adapter SeedEstimates
open TorusLevels.PreparedPlan.DirectCommon.IssuedBelts

/-- The tariff is fixed on the physical frame of the marked gate. -/
def arcTerms (t : WireTariff) (j₀ : t.paths) (inv : CompositeHeights.Airy qbar)
    (order : ℕ) : LabelTerms where
  tariff := t
  plan := j₀
  inv := inv
  N := 2 ^ order
  frame := (S₀).active A.physical.commonCode A.physical.rampIndex

variable (t : WireTariff) (j₀ : t.paths) (inv : CompositeHeights.Airy qbar)
  (pool : Pool) (l r clk : L) {j : ℕ} (hj : 0 < (j : ℤ)) {k₀ : ℕ}
  {H H₀ : ℝ}

include f in
set_option maxHeartbeats 400000 in
/-- Produce the invoice and the inequalities on its budgets consumed by
the physical steps, before selecting the completed marking. -/
theorem arc_invoice (n : ℕ) (hs : t.shape j₀ = S₀) (hr : t.ramp j₀ = R)
    (hk : 2 ≤ k) (scale : k = (k₀ : ℝ))
    (hP : ∀ i, P i ≠ 0) (hβ : ι q.β ≠ 0) (hθ : ι θ ≠ 0)
    (hl : 2 ^ b₀ * j = (e l : ℕ)) (hy : 2 ^ b₀ * j = (e r : ℕ))
    (m₀ : ℕ) (ht : 2 ^ b₀ * m₀ = (e clk : ℕ)) (tl : clk ≠ l) (tr : clk ≠ r)
    (hn : Real.log (2 ^ b₀ : ℕ) ≤ k)
    (hdl : Real.log (e l : ℕ) ≤ k) (hdt : Real.log (e clk : ℕ) ≤ k)
    (hp : ∀ i, Arith.height ((U.coeff P i) ^ (2 ^ b₀)) ≤ k)
    (hH : 1 ≤ H) (hm : 0 ≤ t.table.rates.mesh)
    (order : Real.log (2 ^ b₀ : ℕ) ≤ t.table.rates.mesh * H)
    (mx : Real.log (e l : ℕ) ≤ t.table.rates.mesh * H₀)
    (my : Real.log (e r : ℕ) ≤ t.table.rates.mesh * H₀)
    (hB : 0 ≤ Bρ) (hcost : ∑ z, Bρ z ≤ t.motion k₀ j₀)
    (clock : ∀ wa, t.ArcBound k₀ pool inv wa → Bρ clk ≤ Emb.mean qbar wa.val)
    (y : V.α → K) (hpow : ∀ i, P i ^ (2 ^ b₀) = y i)
    (coord : ∀ i, PhysicalRatios.common V B k R i *
        (2 * Arith.height (rampValues (ι q.β) (ι θ) (multiplier p ⌊ramp B k⌋₊ ^ m)
          (code B true R R k) true y i) + 1) ≤ (4 + R : ℝ) * H) :
    ∃ bill : TerminalEstimate (A.arcTerms t j₀ inv b₀) k₀ H₀ H pool K e clk n,
      bill.x = l ∧ bill.y = r ∧ bill.l₀ = j ∧
      bill.u = A.ordinaryBudget U (2 ^ n) P hρ (by positivity) true l r e hj ∧
      bill.regular.m ≤ axes e l clk (1 + 3 * (2 ^ n)) ∧
      ∀ (U' : ShutterRoots.Marking (2 ^ b₀) (multiplier p ⌊ramp B k⌋₊ ^ m)
        (code B true R R k) (ι q.β) (ι θ))
        (P' : V.α → K) (f' : V.α → Puiseux L K) (hP' : ∀ i, P' i ≠ 0),
        (∀ i, P' i ^ (2 ^ b₀) = P i ^ (2 ^ b₀)) → ∀ i,
        (A.initial U' P' f' hP' hβ hθ true l clk j m₀ i).fare e (2 ^ n) hρ (2 ^ b₀) ≤
          bill.regular := by
  have motion : 0 ≤ t.motion k₀ j₀ := (Finset.sum_nonneg fun z _ => hB z).trans hcost
  obtain ⟨reg, fare, ax, off, pure⟩ := A.arc_prefix U (2 ^ n) P f hρ hP hβ hθ l clk j m₀
    hl ht hk hn hdl hdt hp hH hm hB hcost
  have hk' : 0 ≤ k := by positivity
  obtain ⟨time, shared⟩ := A.arc_slopes U (2 ^ n) P hρ hk' hj clk hl hy tl tr y hpow hH
    motion order hcost coord
  have hstation : PacketTable.stationary t.shape t.ramp j₀ t.table.rates.mesh =
      7 + 8 * ((S₀).R : ℝ) * (1 + t.table.rates.mesh) +
      2 * Fintype.card (S₀).Q * (4 + (R : ℝ)) := by
    unfold PacketTable.stationary
    rw [hs, hr]
  refine ⟨⟨l, r, j, A.ordinaryBudget U (2 ^ n) P hρ hk' true l r e hj,
    reg, hl, hy, fun _ _ => rfl, mx, my, ?_, fun wa h => time.trans (clock wa h),
    ?_, ?_⟩, rfl, rfl, rfl, rfl, ax, fare⟩
  · simpa only [arcTerms, hs, Nat.cast_pow, Nat.cast_ofNat, scale] using off
  · intro z _
    refine le_trans ?_ (le_of_eq (congrArg (· + t.motion k₀ j₀) hstation.symm))
    exact shared z
  · intro z
    refine le_trans ?_ (le_of_eq (congrArg (· + t.motion k₀ j₀) hstation.symm))
    by_cases hz : z = clk
    · simpa only [if_pos hz] using pure z
    · simpa only [if_neg hz] using pure z

end
end SectionConjecture.LogBound.Coding.SmallColumns.Table
