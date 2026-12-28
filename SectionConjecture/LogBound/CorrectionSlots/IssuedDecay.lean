import SectionConjecture.LogBound.CorrectionSlots.TableDecay
import SectionConjecture.LogBound.CorrectionSlots.SlotBudgetValues

/-!
# One degree and decay estimate for the two physical scalar lists

The coding pair and bound for the basis and time coordinates are fixed
first. Neither the multiplier, the realization of the physical table,
the place of the sample nor the selected step affects the threshold.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.Coding.SmallColumns

open Filter Scales PriceBounds JointPlan.Centres FactorialColumns
open OAI.NumberTheory.Transcendence Groups PadicSchanuel Encoding EncodingParameters
open OutputJets Components Polynomials Brackets MovingGates.Radial Arith PeriodBounds
open RegisterMatch MarkedWindows MvPolynomial Polylogarithm PolyAction PhysicalRatios
open PhysicalTape (eventually_ramp_envelope eventually_factorial_slot slotBudget_values)
open scoped Classical

variable {F : Type} [Field F] [NumberField F] {V : FI}
  {θ : F} {p : Nat.Primes} {R : ℕ}

set_option maxHeartbeats 400000 in
/-- The two monomial premises of the packed matrix comparison, uniformly
over all data selected after the fixed scalar transmission parameters. -/
theorem eventually_table_decay (q : Pair V p θ R) (hR : 1 < R)
    (B : Band) (c : ℝ) {C : ℝ} (hC : 1 ≤ C) :
    ∃ G : ℝ, 1 ≤ G ∧ ∀ᶠ k : ℝ in atTop, ∀ {α s : ℝ}, B.admits α s →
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
        let f := (parameters V T W hR sel anchor).layout (Request h d)
        (∀ u ∈ f.shape.support (A.physical.step side),
          (u.degree : ℝ) ≤ Fintype.card (output V) *
            ((⌈k ^ (4 * B.upper)⌉₊ : ℝ) * (G * ramp B k))) ∧
        (∀ u ∈ f.shape.support (A.physical.step side),
          0 < u (.inr 2) ∧ ‖monoEval u y‖ ≤ Real.exp (-(k ^ s / 2 * u (.inr 2)))) := by
  obtain ⟨G, hG, paid⟩ := eventually_ramp_envelope V B R
    (PhysicalRatios.degree (V := V) R (-1)) (PhysicalRatios.degree (V := V) R (difference q.fixed))
    c hC
  refine ⟨G, hG, ?_⟩
  filter_upwards [paid, eventually_ge_atTop (1 : ℝ), eventually_factorial_slot B R (by omega)]
    with k pay hk hf
  intro α s adm K _ ι b T W h d sel v anchor a m E x A side y D base hw ht hb hp small f
  obtain ⟨fixed, other⟩ := pay adm
  obtain ⟨cap, shutter⟩ := other side
  obtain ⟨point, omitted⟩ := slotBudget_values base hC hw ht hb hp hf
  exact ⟨A.playback_degree side hk cap,
    A.playback_decay side y hk hC fixed shutter point omitted small⟩

end SectionConjecture.LogBound.Coding.SmallColumns
