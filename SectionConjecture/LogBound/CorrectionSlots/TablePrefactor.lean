import SectionConjecture.LogBound.CorrectionSlots.PhysicalStepNorm
import SectionConjecture.LogBound.Coding.PhysicalPolylogTail
import SectionConjecture.LogBound.Coding.ArcFunding

/-!
# The cost before the exponential tail on the physical table

The common degree bound from the ramp estimate is eventually at most
a fixed power of the scale. Together with the norm of the complete
packed lists this makes the prefactor polynomial, uniformly over all
tables and both steps.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.Coding.SmallColumns

open Filter Real Scales PriceBounds JointPlan.Centres FactorialColumns OutputJets Components
open OAI.NumberTheory.Transcendence Groups PadicSchanuel Encoding EncodingParameters
open RegisterMatch MvPolynomial
open scoped Classical MvPolynomialNorm

private theorem table_degree_cap (B : Band) (R n : ℕ) {k G : ℝ}
    (hk : 2 ≤ k) (hn : (n : ℝ) ≤ k) (hG : 1 ≤ G) (hg : G ≤ k) :
    let D := (n : ℝ) * ((⌈k ^ (4 * B.upper)⌉₊ : ℝ) * (G * ramp B k))
    0 ≤ D ∧ 1 + D ≤ k ^ 6 := by
  intro D
  have h1 : 1 ≤ k := by linarith only [hk]
  have h0 := zero_le_one.trans h1
  have hr : ramp B k ≤ k := by
    unfold ramp
    exact rpow_le_self_of_one_le h1 (by unfold Band.lower; linarith only [code.upper_pos B])
  have hr0 := zero_le_one.trans (code.ramp_one B h1)
  have hp := mul_nonneg (zero_le_one.trans hG) hr0
  have cut : (⌈k ^ (4 * B.upper)⌉₊ : ℝ) ≤ k ^ 2 := by
    have hh := code.cutoff_le B true R R h1
    rw [code.cutoff_eq B true R R h0] at hh
    rw [sq]
    exact hh.trans (mul_le_mul hk (rpow_le_self_of_one_le h1
      (by linarith only [code.upper_le B])) (rpow_nonneg h0 _) h0)
  have hD : D ≤ k ^ 5 := by
    calc
      D ≤ k * (k ^ 2 * (k * k)) :=
        mul_le_mul hn (mul_le_mul cut (mul_le_mul hg hr hr0 h0) hp (sq_nonneg k))
          (mul_nonneg (Nat.cast_nonneg _) hp) h0
      _ = k ^ 5 := by ring
  refine ⟨mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hp), ?_⟩
  have h5 := one_le_pow₀ (n := 5) h1
  rw [show 6 = 5 + 1 from rfl, pow_succ]
  linarith only [hD, h5, mul_le_mul_of_nonneg_left hk (zero_le_one.trans h5)]

/-- The uniform degree cap on the physical ramp costs at most a sixth
power even after including the constant monomial. This is the base
of the support count for the scalar codes in trcal 449–475. -/
theorem eventually_table_degree_cap (V : FI) (B : Band) {G : ℝ} (hG : 1 ≤ G) :
    ∀ᶠ k : ℝ in atTop,
      let D := (Fintype.card (output V) : ℝ) *
        ((⌈k ^ (4 * B.upper)⌉₊ : ℝ) * (G * ramp B k))
      0 ≤ D ∧ 1 + D ≤ k ^ 6 := by
  filter_upwards [eventually_ge_atTop (2 : ℝ), eventually_ge_atTop (Fintype.card (output V) : ℝ),
    eventually_ge_atTop G] with k hk hn hg
  exact table_degree_cap B 0 (Fintype.card (output V)) hk hn hG hg

private theorem table_cost_cap (R : ℕ) {k D : ℝ} (hk : 2 ≤ k)
    (hR : (R : ℝ) ≤ k) (hf : ((R - 1).factorial : ℝ) ≤ k)
    (hD : 0 ≤ D) (hd : 1 + D ≤ k ^ 6) :
    physicalTailCost R D ≤ k ^ (3 + 6 * R) := by
  have h0 : 0 ≤ k := by linarith only [hk]
  have h : (R : ℝ) * ((R - 1).factorial * 2) ≤ k ^ 3 := by
    calc
      _ ≤ k * (k * k) := mul_le_mul hR (mul_le_mul hf hk (by norm_num) h0) (by positivity) h0
      _ = k ^ 3 := by ring
  rw [physicalTailCost, pow_add k 3, pow_mul k 6]
  exact mul_le_mul h (pow_le_pow_left₀ (by positivity) hd _) (by positivity) (by positivity)

/-- Keep the polynomial exponent for estimates that only have the
first power of a monomial available. -/
theorem eventually_polynomial_prefactor (V : FI) (B : Band) (R : ℕ) {G : ℝ} (hG : 1 ≤ G) :
    ∃ N : ℕ, ∀ᶠ k : ℝ in atTop,
      ∀ {K F : Type} [Field K] [Field F] [NumberField F]
      {θ : F} {p : Nat.Primes} {ι : F →+* K} {q : Pair V p θ R}
      {b : Polynomials V q.β R} {T W : FI} {h d : ℕ} {hR : 1 < R}
      {sel v : Fin h → V.α} {anchor : Fin h} {a m : ℕ} {c : ℝ}
      {E : (FixedColumns.equations V T R).α → MvPolynomial V.α K}
      {x : V.α → PowerSeries F} (A : Table ι q b T W d hR sel v anchor a B m c k E x)
      (step o : Bool) (i : ((parameters V T W hR sel anchor).layout (Request h d)).shape.In),
      ‖A.physical.step step o i‖ * physicalTailCost R
        (Fintype.card (output V) * ((⌈k ^ (4 * B.upper)⌉₊ : ℝ) * (G * ramp B k))) ≤ k ^ N := by
  let e := 5 + code.feeDegree (arity V) R
  let N := 1 + e + (3 + 6 * R)
  refine ⟨N, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℝ), eventually_ge_atTop (Fintype.card (output V) : ℝ),
    eventually_ge_atTop G, eventually_ge_atTop (R : ℝ),
    eventually_ge_atTop ((R - 1).factorial : ℝ)]
    with k hk hn hg hR hf
  have h0 : 0 ≤ k := by linarith only [hk]
  obtain ⟨hD, hd⟩ := table_degree_cap B R (Fintype.card (output V)) hk hn hG hg
  have price := table_cost_cap R hk hR hf hD hd
  intro K F _ _ _ θ p ι q b T W h d pos sel v anchor a m c E x A step o i
  have norm : ‖A.physical.step step o i‖ ≤ k ^ (1 + e) := by
    rw [pow_add, pow_one]
    exact (A.norm_step step o i).trans (mul_le_mul_of_nonneg_right hk (pow_nonneg h0 _))
  rw [show N = (1 + e) + (3 + 6 * R) from rfl, pow_add]
  exact mul_le_mul norm price (by unfold physicalTailCost; positivity) (pow_nonneg h0 _)

/-- At the common degree cap, the entire coefficient prefactor costs at
most `exp k` before choosing the field, table, shutter step or input slot. -/
theorem eventually_table_prefactor (V : FI) (B : Band) (R : ℕ) {G : ℝ} (hG : 1 ≤ G) :
    ∀ᶠ k : ℝ in atTop, ∀ {K F : Type} [Field K] [Field F] [NumberField F]
      {θ : F} {p : Nat.Primes} {ι : F →+* K} {q : Pair V p θ R}
      {b : Polynomials V q.β R} {T W : FI} {h d : ℕ} {hR : 1 < R}
      {sel v : Fin h → V.α} {anchor : Fin h} {a m : ℕ} {c : ℝ}
      {E : (FixedColumns.equations V T R).α → MvPolynomial V.α K}
      {x : V.α → PowerSeries F} (A : Table ι q b T W d hR sel v anchor a B m c k E x)
      (step o : Bool) (i : ((parameters V T W hR sel anchor).layout (Request h d)).shape.In),
      ‖A.physical.step step o i‖ * physicalTailCost R
        (Fintype.card (output V) * ((⌈k ^ (4 * B.upper)⌉₊ : ℝ) * (G * ramp B k))) ≤ exp k := by
  obtain ⟨N, bound⟩ := eventually_polynomial_prefactor V B R hG
  filter_upwards [bound, eventually_ge_atTop (0 : ℝ),
    (Real.isLittleO_pow_exp_atTop (n := N)).def one_pos] with k cap hk small
  have poly : k ^ N ≤ exp k := by
    simpa only [Real.norm_of_nonneg (pow_nonneg hk N), Real.norm_of_nonneg (exp_pos k).le,
      one_mul] using small
  intro K F _ _ _ θ p ι q b T W h d pos sel v anchor a m c E x A step o i
  exact (cap A step o i).trans poly

end SectionConjecture.LogBound.Coding.SmallColumns
