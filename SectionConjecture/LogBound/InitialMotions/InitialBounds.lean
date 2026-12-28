import SectionConjecture.LogBound.InitialMotions.StepFares
import SectionConjecture.LogBound.InitialMotions.Physical

/-!
# Component bounds for the pure coordinates of one table

Trchoice 61–88, trwindow 316–335 and pojunction 155–164. Only the
deep and time slots contribute pole orders. The displacement rate
is shared, including for the constant coordinates.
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

private theorem slot_h (n : ℕ) (t : L) (j : ℕ) (v : Option Nat.Primes)
    (σ : K →+* completedAt v) (z : L) :
    ((Source.slot t j).fare e D hρ n).h v σ z ≤ ρ v σ z + infinity v := by
  change (PriceChange.TerminalBudget.variableFare e n D (1 : Kˣ) t j).h v σ z ≤ _
  rw [PriceChange.TerminalBudget.variableFare_h]
  refine le_trans ?_ (le_add_of_nonneg_left ((hρ z).nonneg v σ))
  change infinity v * (Pi.single t (1 : ℝ) : L → ℝ) z ≤ _
  by_cases h : z = t
  · simp [h]
  · simpa [h] using infinity_nonneg v

/-- Per-coordinate hypotheses for pooling the pure steps. The
height test concerns the unrooted input and is independent of
the marking of its root. -/
theorem initial_bounds (hP : ∀ i, P i ≠ 0) (hβ : ι q.β ≠ 0) (hθ : ι θ ≠ 0)
    (arc : Bool) (l t : L) (j m₀ : ℕ)
    (hl : 2 ^ b₀ * j = (e l : ℕ)) (ht : arc = true → 2 ^ b₀ * m₀ = (e t : ℕ))
    {κ : ℝ} (hk : 2 ≤ κ) (hn : Real.log (2 ^ b₀ : ℕ) ≤ κ)
    (hdl : Real.log (e l : ℕ) ≤ κ) (hdt : arc = true → Real.log (e t : ℕ) ≤ κ)
    (hp : ∀ i, Arith.height ((U.coeff P i) ^ (2 ^ b₀)) ≤ κ)
    (i : (parameters V T W hR sel anchor).model.Q) :
    let w := (A.initial U P f hP hβ hθ arc l t j m₀ i).fare e D hρ (2 ^ b₀)
    w.m ≤ axes e l t (1 + 3 * D) ∧
      (∀ v σ z, w.h v σ z ≤ ρ v σ z + infinity v) ∧
      w.offset ≤ 70 * ((1 + (D : ℝ)) * κ) := by
  have pos (a : L) : (0 : L → ℤ) ≤ Pi.single a (((1 + 3 * D : ℕ) : ℤ) * (e a : ℤ)) :=
    Pi.single_nonneg.mpr (by positivity)
  dsimp only [initial]
  split
  · obtain ⟨hm, -, hb⟩ := Source.slot_fare e D hρ _ l j hl hk hdl
    refine ⟨?_, slot_h D hρ _ l j, hb⟩
    rw [hm, PriceChange.TerminalBudget.axes]
    push_cast
    exact le_add_of_nonneg_right (by apply Pi.single_nonneg.mpr; positivity)
  split
  next h =>
    obtain ⟨hm, -, hb⟩ := Source.slot_fare e D hρ _ t m₀ (ht h.1) hk (hdt h.1)
    refine ⟨?_, slot_h D hρ _ t m₀, hb⟩
    rw [hm, PriceChange.TerminalBudget.axes]
    push_cast
    exact le_add_of_nonneg_left (by apply Pi.single_nonneg.mpr; positivity)
  generalize_proofs hx
  obtain ⟨hm, hh, hb⟩ := Source.shifted_fare e D hρ l (2 ^ b₀) hx
    (ShutterRoots.Marking.perturb (V := V) f i) hk hn (hp i)
  exact ⟨hm.le.trans (add_nonneg (pos l) (pos t)), fun v σ z => by
    rw [hh]; exact le_add_of_nonneg_right (infinity_nonneg v), hb⟩

end
end SectionConjecture.LogBound.Coding.SmallColumns.Table
