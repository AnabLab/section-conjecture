import SectionConjecture.LogBound.CorrectionSlots.IssuedDecay
import SectionConjecture.LogBound.CorrectionSlots.TablePrefactor
import SectionConjecture.LogBound.CorrectionSlots.CodeDecay
import SectionConjecture.LogBound.Coding.PhysicalPlayback
import SectionConjecture.LogBound.TorusExpansion.PlaybackLoss

/-!
# A single threshold for scalar playback

The switch pair, clearing polynomials and matrix exponent are fixed before
the scale is chosen. Both shutter steps then use the same error budgets
for the ordinary jets, the physical columns and the final matrix.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.Coding.SmallColumns

open Filter Scales PriceBounds JointPlan.Centres FactorialColumns TorusExpansion
open OAI.NumberTheory.Transcendence Groups PadicSchanuel Encoding EncodingParameters
open OutputJets Components RegisterMatch MvPolynomial PolyAction
open scoped Classical MvPolynomialNorm

variable {F : Type} [Field F] [NumberField F] {V : FI}
  {θ : F} {p : Nat.Primes} {R : ℕ}

/-- The two support bounds and the three numerical comparisons needed
to pass from the ordinary jets of a table to its packed matrix. -/
def PlaybackPrices {K : Type} [Field K] {ι : F →+* K} {q : Pair V p θ R}
    {b : Polynomials V q.β R} {T W : FI} {h d : ℕ} {hR : 1 < R}
    {sel v : Fin h → V.α} {anchor : Fin h} {a m : ℕ} {B : Band} {c k : ℝ}
    {E : (FixedColumns.equations V T R).α → MvPolynomial V.α K} {x : V.α → PowerSeries F}
    (A : Table ι q b T W d hR sel v anchor a B m c k E x)
    (side : Bool) (y : output V → ℂ) (s : ℝ) (N : ℕ) (ε : ℝ) : Prop :=
  let f := (parameters V T W hR sel anchor).layout (Request h d)
  ∃ D : ℝ, 0 ≤ D ∧ Encoding.decay k s 0 ≤ 1/2 ∧
    (∀ u ∈ f.shape.support (A.physical.step side), (u.degree : ℝ) ≤ D) ∧
    (∀ u ∈ f.shape.support (A.physical.step side),
      0 < u (.inr 2) ∧ ‖monoEval u y‖ ≤ Real.exp (-(k ^ s / 2 * u (.inr 2)))) ∧
    (∀ o i, ‖A.physical.step side o i‖ *
        (physicalTailCost R D * Encoding.decay k s (code B true R R k).K) +
      ‖playbackScale R (q.a * b.a)‖ * (Real.exp k * ordinaryError B k) ≤ columnError B k) ∧
    Fintype.card (Low (output V) R) * (Real.exp k * playbackError B k) ≤ ordinaryError B k ∧
    (k ^ 2 + 1) ^ N * columnError B k ≤ Real.exp (-(k ^ (1 + ε)))

set_option maxHeartbeats 400000 in
/-- The threshold is uniform over admitted pairs, table realizations,
shutter steps and all output values satisfying the physical slot bounds. -/
theorem eventually_playback_prices (q : Pair V p θ R) (b : Polynomials V q.β R) (hR : 1 < R)
    (B : Band) (c : ℝ) {C : ℝ} (hC : 1 ≤ C) (N : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (small : ε < B.lower / 5) :
    ∀ᶠ k : ℝ in atTop, ∀ {α s : ℝ}, B.admits α s →
      ∀ {K : Type} [Field K] {ι : F →+* K} {T W : FI} {h d : ℕ}
        {sel v : Fin h → V.α} {anchor : Fin h} {a m : ℕ}
        {E : (FixedColumns.equations V T R).α → MvPolynomial V.α K} {x : V.α → PowerSeries F}
        (A : Table ι q b T W d hR sel v anchor a B m c k E x)
        (side : Bool) (y : output V → ℂ) {D₀ : ℕ},
        Base D₀ (code B true R R k).H y →
        y (.inr 4) = (if side then 1 else 2) →
        ‖y (.inr 0)‖ ≤ Real.exp C → ‖y (.inl (.inr ()))‖ ≤ Real.exp C →
        (∀ i, ‖y (.inl (.inl i))‖ ≤ Real.exp (C * k ^ (B.α + 10 * B.upper))) →
        ‖y (.inr 2)‖ ≤ Real.exp (-(k ^ s)) →
        PlaybackPrices A side y s N ε := by
  obtain ⟨G, hG, support⟩ := eventually_table_decay q hR B c hC
  filter_upwards [support, eventually_table_prefactor V B R hG, eventually_code_decay B R,
    eventually_ordinaryError B (Fintype.card (Low (output V) R)),
    eventually_columnError B ‖playbackScale R (q.a * b.a)‖,
    eventually_matrix_error B N hε small, eventually_ge_atTop (1 : ℝ)]
    with k bounds prefactor cutoff ordinary column matrix hk
  intro α s adm K _ ι T W h d sel v anchor a m E x A side y D₀ base hw ht hb hp rampSmall
  obtain ⟨degree, decay⟩ := bounds adm A side y base hw ht hb hp rampSmall
  obtain ⟨half, tail⟩ := cutoff adm
  have hg := mul_nonneg (zero_le_one.trans hG) (zero_le_one.trans (code.ramp_one B hk))
  let D := (Fintype.card (output V) : ℝ) * ((⌈k ^ (4 * B.upper)⌉₊ : ℝ) * (G * ramp B k))
  have hD : 0 ≤ D := mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hg)
  refine ⟨D, hD, half, degree, decay, ?_, ordinary, matrix⟩
  intro o i
  have hd : 0 ≤ Encoding.decay k s (code B true R R k).K := (Real.exp_pos _).le
  exact column hd (prefactor A side o i) tail

end SectionConjecture.LogBound.Coding.SmallColumns
