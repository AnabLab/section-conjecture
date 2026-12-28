import SectionConjecture.LogBound.JointPlan.Centres.UniformColumnLimit
import SectionConjecture.LogBound.JointPlan.Centres.PaidPlayback
import SectionConjecture.LogBound.JointPlan.Centres.PlaybackLogChange
import SectionConjecture.LogBound.CorrectionSlots.PlaybackPrices
import SectionConjecture.LogBound.CorrectionSlots.SmallStep

/-!
# Uniform prices before choosing the physical table

First choose a matrix exponent and an inverse bound for all selectors
and anchors on the fixed registers. A single threshold then applies to
both terminal tuples, including the perturbed point coordinates. The
Hodge data and the realization of the table can be chosen afterwards.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.WireSide

open Filter Scales Coding OutputJets Components TorusExpansion
open OAI.NumberTheory.Transcendence Groups PadicSchanuel Encoding EncodingParameters
open FactorialColumns (PhysicalJetBounds)
open SmallColumns (PlaybackPrices eventually_playback_prices eventually_small_step)
open scoped Classical

variable {F : Type} [Field F] [NumberField F] {V : FI}
    {θ : F} {P : Nat.Primes} {R : ℕ}

/-- The numerical consequences of the terminal slot estimates at one scale.
The selector, the arc and the table are all quantified inside the bound. -/
structure PlaybackAt (q : Coding.OutputJets.Pair V P θ R) (b : Polynomials V q.β R) (hR : 1 < R)
    (B : Band) (c C : ℝ) (N : ℕ) (ε : ℝ) (k : ℕ) : Prop where
  two : 2 ≤ (k : ℝ)
  column : columnError B k ≤ 1
  slots : ∀ {α s : ℝ}, B.admits α s →
    ∀ {K : Type} [Field K] {ι : F →+* K} {T W : FI} {h d : ℕ}
      {sel v : Fin h → V.α} {anchor : Fin h} {a m : ℕ}
      {E : (FixedColumns.equations V T R).α → MvPolynomial V.α K} {x : V.α → PowerSeries F}
      (U : SmallColumns.Table ι q b T W d hR sel v anchor a B m c k E x)
      (side : Bool) (y : output V → ℂˣ) (Y : output V → ℂ) {D : ℕ},
      Base D (code B true R R k).H (fun i => (y i).val) →
      (y (.inr 4)).val = (if side then 1 else 2) →
      PhysicalJetBounds R k y Y →
      ‖(y (.inr 0)).val‖ ≤ Real.exp C → ‖(y (.inl (.inr ()))).val‖ ≤ Real.exp C →
      (∀ i, ‖(y (.inl (.inl i))).val‖ ≤ Real.exp (C * (k : ℝ) ^ (B.α + 10 * B.upper))) →
      ‖(y (.inr 2)).val‖ ≤ Real.exp (-((k : ℝ) ^ s)) →
      PlaybackPrices U side (fun i => (y i).val) s N ε ∧
      let f := (FactorialColumns.parameters V T W hR sel anchor).layout (Request h d)
      ∀ o i l, ‖(f.shape.lifts (U.physical.step side) Y o i).coeff l‖ ≤ 1

set_option maxHeartbeats 400000 in
/-- At a fixed matrix exponent, intersect the two estimates before
specializing to any sampled tuple. -/
theorem eventually_playback_at (q : Coding.OutputJets.Pair V P θ R) (b : Polynomials V q.β R) (hR : 1 < R)
    (B : Band) (c : ℝ) {C : ℝ} (hC : 1 ≤ C) (N : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (small : ε < B.lower / 5) :
    ∀ᶠ k : ℕ in atTop, PlaybackAt q b hR B c C N ε k := by
  have hn : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hn.eventually (eventually_ge_atTop 2),
    hn.eventually (eventually_playback_prices q b hR B c hC N hε small),
    hn.eventually (eventually_small_step q hR B c hC),
    hn.eventually (eventually_matrix_error B N hε small)] with k hk prices lift matrix
  refine ⟨hk, ?_, ?_⟩
  · have one : 1 ≤ ((k : ℝ) ^ 2 + 1) ^ N := one_le_pow₀ (le_add_of_nonneg_left (sq_nonneg _))
    refine (le_mul_of_one_le_left (columnError_nonneg B k) one).trans (matrix.trans ?_)
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  · intro α s adm K _ ι T W h d sel v anchor a m E x U side y Y D base hw bounds ht hb hp hu
    let z : output V → ℂ := fun i => (y i).val
    exact ⟨prices adm U side z base hw ht hb hp hu,
      lift adm U side z base hw ht hb hp hu Y bounds.spin_eq⟩

/-- One exponent for the comparison and one for the inverse suffice
before the selector, anchor and scale are known. -/
theorem uniform_playback (V T W : FI) (h d : ℕ)
    (q : Coding.OutputJets.Pair V P θ R) (b : Polynomials V q.β R) (hR : 1 < R)
    (B : Band) (c : ℝ) {C : ℝ} (hC : 1 ≤ C) {ε : ℝ} (hε : 0 ≤ ε)
    (small : ε < B.lower / 5) :
    ∃ N n : ℕ,
      (∀ (sel : Fin h → V.α) (a : Fin h),
        ColumnLimit (FactorialColumns.parameters V T W hR sel a) (Request h d) N) ∧
      (∀ (sel : Fin h → V.α) (a : Fin h),
        PlaybackAllowance ((FactorialColumns.parameters V T W hR sel a).layout (Request h d)).shape n) ∧
      ∀ᶠ k : ℕ in atTop, PlaybackAt q b hR B c C N ε k := by
  obtain ⟨N, limit⟩ := uniform_column_limit V T W h d hR
  obtain ⟨n, inverse⟩ := uniform_playback_allowance V T W h d hR
  exact ⟨N, n, limit, inverse, eventually_playback_at q b hR B c hC N hε small⟩

end SectionConjecture.LogBound.JointPlan.Centres.WireSide
