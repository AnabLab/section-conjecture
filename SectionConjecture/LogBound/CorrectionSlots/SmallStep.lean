import SectionConjecture.LogBound.CorrectionSlots.IssuedDecay
import SectionConjecture.LogBound.CorrectionSlots.TablePrefactor
import SectionConjecture.LogBound.CorrectionSlots.CodeDecay
import SectionConjecture.LogBound.Coding.PhysicalLiftNorm

/-!
# The physical lift at zero cutoff

All scalar slots and every first derivative used for a polynomial copy
have the same order. The remaining derivative slots carry zero weight.
Thus a single polynomial prefactor and the first power of the ramp
decay control every coefficient of the actual lift.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.MarkedWindows.PhysicalTape

open OAI.NumberTheory.Transcendence Groups PadicSchanuel.Polylogarithm
open RegisterMatch FinalReturns
open scoped Classical

/-- At every address of the enlarged shape, the lift can be calculated
at order `z.R`. Unused derivative slots give zero at both orders. -/
theorem lifts_step {V : FI} {z : Parameters} {I : Type} [Fintype I] [DecidableEq I]
    (T : PhysicalTape V z I) (side : Bool) (Y : z.model.Q → ℂ)
    (o : Bool) (i : (z.layout I).shape.In) :
    (z.layout I).shape.lifts (T.step side) Y o i = lift z.R (T.step side o i) Y := by
  change lift ((z.layout I).shape.level i) (T.step side o i) Y = _
  rcases i with j | j
  · rfl
  by_cases hit : ∃ μ : I, PolynomialCopies.axis (Y := z.model.Y) z.model.d μ = j
  · obtain ⟨μ, rfl⟩ := hit
    have order : (z.layout I).shape.level (.inr (PolynomialCopies.axis z.model.d μ)) = z.R :=
      PolynomialCopies.order z.model (z.layout I).positive (z.layout I).anchor μ
    rw [order]
  · have zero : T.step side o (.inr j) = 0 :=
      PolynomialCopies.inactive z.model (z.layout I).positive (z.layout I).anchor
        (T.base side + correction (z.layout I) T.r) T.w o j hit
    simp [zero, lift, qLift]

end SectionConjecture.LogBound.MarkedWindows.PhysicalTape

namespace SectionConjecture.LogBound.Coding.SmallColumns

open Filter Scales PriceBounds JointPlan.Centres FactorialColumns
open OAI.NumberTheory.Transcendence Groups PadicSchanuel Encoding EncodingParameters
open OutputJets Components RegisterMatch MvPolynomial Polylogarithm PolyAction
open scoped Classical MvPolynomialNorm

private theorem small_entry {Q : Type} (u : Q) (R : ℕ) (w : MonomialWeights Q)
    (y Y : Q → ℂ) (hy : spin ∘ Y = y) {W k s : ℝ} {N : ℕ} (hk : 0 ≤ k) (hW : 0 ≤ W)
    (half : Encoding.decay k s 0 ≤ 1/2)
    (degree : ∀ m ∈ w.support, (m.degree : ℝ) ≤ W)
    (dec : ∀ m ∈ w.support, 0 < m u ∧ ‖monoEval m y‖ ≤ Real.exp (-(k ^ s / 2 * m u)))
    (price : ‖w‖ * physicalTailCost R W ≤ k ^ N)
    (paid : k ^ N * Encoding.decay k s 0 ≤ 1) : ‖lift R w Y‖ ≤ 1 := by
  have hd : 0 ≤ Encoding.decay k s 0 := (Real.exp_pos _).le
  have small (m) (hm : m ∈ w.support) : ‖monoEval m (spin ∘ Y)‖ ≤ Encoding.decay k s 0 := by
    rw [hy]
    obtain ⟨pos, bound⟩ := dec m hm
    refine bound.trans ?_
    rw [Encoding.decay, Nat.cast_zero, zero_add, mul_one, Real.exp_le_exp, neg_le_neg_iff]
    have one : 1 ≤ (m u : ℝ) := by exact_mod_cast Nat.succ_le_of_lt pos
    exact le_mul_of_one_le_right (div_nonneg (Real.rpow_nonneg hk s) (by norm_num)) one
  refine (physicalLift_small u R w Y hW hd half degree small).trans ?_
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right price hd).trans paid

variable {F : Type} [Field F] [NumberField F] {V : FI}
  {θ : F} {p : Nat.Primes} {R : ℕ}

set_option maxHeartbeats 400000 in
/-- A single threshold puts the coefficients of both lifts in the unit ball,
uniformly over all table realizations and all choices of normalized logarithms. -/
theorem eventually_small_step (q : Pair V p θ R) (hR : 1 < R)
    (B : Band) (c : ℝ) {C : ℝ} (hC : 1 ≤ C) :
    ∀ᶠ k : ℝ in atTop, ∀ {α s : ℝ}, B.admits α s →
      ∀ {K : Type} [Field K] {ι : F →+* K} {b : Polynomials V q.β R}
        {T W : FI} {h d : ℕ} {sel v : Fin h → V.α} {anchor : Fin h} {a m : ℕ}
        {E : (FixedColumns.equations V T R).α → MvPolynomial V.α K} {x : V.α → PowerSeries F}
        (A : Table ι q b T W d hR sel v anchor a B m c k E x)
        (side : Bool) (y : output V → ℂ) {D : ℕ},
        Base D (code B true R R k).H y →
        y (.inr 4) = (if side then 1 else 2) →
        ‖y (.inr 0)‖ ≤ Real.exp C → ‖y (.inl (.inr ()))‖ ≤ Real.exp C →
        (∀ i, ‖y (.inl (.inl i))‖ ≤ Real.exp (C * k ^ (B.α + 10 * B.upper))) →
        ‖y (.inr 2)‖ ≤ Real.exp (-(k ^ s)) →
        ∀ Y : output V → ℂ, spin ∘ Y = y →
        let f := (parameters V T W hR sel anchor).layout (Request h d)
        ∀ o i l, ‖coeff l (f.shape.lifts (A.physical.step side) Y o i)‖ ≤ 1 := by
  obtain ⟨G, hG, support⟩ := eventually_table_decay q hR B c hC
  obtain ⟨N, price⟩ := eventually_polynomial_prefactor V B R hG
  filter_upwards [support, price, eventually_code_decay B R, eventually_lift_small B N,
    eventually_ge_atTop (1 : ℝ)] with k bounds prefactor cutoff absorb hk
  intro α s adm K _ ι b T W h d sel v anchor a m E x A side y D base hw ht hb hp rampSmall Y hy f
  obtain ⟨degree, decay⟩ := bounds adm A side y base hw ht hb hp rampSmall
  have hg := mul_nonneg (zero_le_one.trans hG) (zero_le_one.trans (code.ramp_one B hk))
  have hW : 0 ≤ (Fintype.card (output V) : ℝ) *
      ((⌈k ^ (4 * B.upper)⌉₊ : ℝ) * (G * ramp B k)) :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hg)
  intro o i l
  have sub := f.shape.support_subset (A.physical.step side) o i
  refine (MvPolynomial.norm_coeff_le l _).trans ?_
  have eq := A.physical.lifts_step side Y o i
  refine (congrArg (fun P => ‖P‖) eq).le.trans ?_
  exact small_entry (.inr 2 : output V) R (A.physical.step side o i) y Y hy
    (zero_le_one.trans hk) hW (cutoff adm).1 (fun m hm => degree m (sub hm))
    (fun m hm => decay m (sub hm)) (prefactor A side o i) (absorb adm)

end SectionConjecture.LogBound.Coding.SmallColumns
