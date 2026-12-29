import SectionConjecture.LogBound.PriceChange.SwitchReadout
import SectionConjecture.LogBound.CorrectionSlots.SmallStep
import SectionConjecture.LogBound.CorrectionSlots.PlaybackPrices

/-!
# Comparing packed scalar flags at one marking

Pojunction 174–189. A pair of successive flags is compared on the
full matrix. The same ambient coordinates are used for both codes,
before any restriction to the test subgroups.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound

open Filter Real Scales PriceBounds JointPlan.Centres FactorialColumns
open OAI.NumberTheory.Transcendence Groups PadicSchanuel Encoding EncodingParameters
open Coding Coding.OutputJets Coding.Components Polynomials Brackets
open MovingGates.Radial Arith PeriodBounds TorusExpansion
open RegisterMatch MarkedWindows MvPolynomial Polylogarithm PolyAction
open scoped Classical MvPolynomialNorm

namespace MarkedWindows.PhysicalTape

variable {V : FI} {z : Parameters} {I : Type} [Fintype I] [DecidableEq I]
  (T : PhysicalTape V z I)

/-- The three codes seen on the scalar path, starting with the shared ramp. -/
def stage : Option Bool → (z.layout I).shape.Code
  | none => T.commonCode
  | some s => T.step s

/-- A common column keeps a subset of the coefficients, without changing
their multiplicities. -/
theorem norm_common_le (o : z.model.O) (j : (z.layout I).shape.In) :
    ‖T.commonCode o j‖ ≤ ‖T.step false o j‖ := by
  have fixed (a) (ha : a ∈ (T.commonCode o j).support) :
      coeff a (T.step false o j) = coeff a (T.commonCode o j) := by
    obtain ⟨l, hl⟩ := T.common_origin ((Shape.mem_support _).mpr ⟨o, j, ha⟩)
    refine T.step_coeff_of_fixed false o j ?_
    by_contra hn
    exact mem_support_iff.mp hl (T.independent l a hn)
  have sub : (T.commonCode o j).support ⊆ (T.step false o j).support := by
    intro a ha
    apply mem_support_iff.mpr
    change coeff a (T.step false o j) ≠ 0
    rw [fixed a ha]
    exact mem_support_iff.mp ha
  rw [MvPolynomial.norm_eq_sum, MvPolynomial.norm_eq_sum]
  refine (Finset.sum_le_sum (s := (T.commonCode o j).support)
    (g := fun a => ‖coeff a (T.step false o j)‖)
    fun a ha => (congrArg norm (fixed a ha)).ge).trans ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => norm_nonneg _

/-- The extra axes in the packed polynomial block do not change the
order used for playback. -/
theorem lifts_stage (s : Option Bool) (Y : z.model.Q → ℂ)
    (o : z.model.O) (i : (z.layout I).shape.In) :
    (z.layout I).shape.lifts (T.stage s) Y o i = lift z.R (T.stage s o i) Y := by
  cases s with
  | some b => exact T.lifts_step b Y o i
  | none =>
    rcases i with i | i
    · rfl
    · exact T.lifts_step false Y o (.inr i)

/-- The shared ramp only uses letters that occur in the first step. -/
theorem stage_support (s : Option Bool) :
    (z.layout I).shape.support (T.stage s) ⊆
      (z.layout I).shape.support (T.step (s.getD false)) := by
  cases s with
  | some b => exact fun _ h => h
  | none =>
    intro a ha
    exact ((ScalarSteps.mem_fixed_iff T.common_fixed (q := T.step false)
      (fun o j _ he => T.step_coeff_of_fixed false o j he)).mp ha).1

end MarkedWindows.PhysicalTape

namespace ScalarSteps

/-- At the logarithm heights allowed in a measured walk, a coefficient
comparison on the packed inputs implies a comparison of the full flags.
Choose the threshold before the codes and the logarithm are known. -/
theorem eventually_close_of_column (S : Shape) (B : Band) (L : ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) (small : ε < B.lower / 5) :
    ∀ᶠ k : ℝ in atTop, ∀ {p q : S.Code} {Y : S.Q → ℂ},
      (∀ j, ‖Y j‖ ≤ L * k ^ 4) →
      (∀ o i m, dist (coeff m (S.lifts p Y o i)) (coeff m (S.lifts q Y o i)) ≤
        columnError B k) →
      S.Close (k ^ (1 + ε)) (S.flag p Y) (S.flag q Y) := by
  obtain ⟨N, lip⟩ := S.lip_model
  filter_upwards [eventually_matrix_error B (3 * N) hε small, eventually_ge_atTop (2 : ℝ),
    eventually_ge_atTop L] with k bound hk hL
  intro p q Y size errors i j
  have one : 1 ≤ k := by linarith only [hk]
  have two : 2 ≤ k ^ 6 := hk.trans (le_self_pow₀ one (by decide))
  have height : ‖Y‖ ≤ k ^ 6 := by
    refine (pi_norm_le_iff_of_nonneg (zero_le_two.trans two)).mpr fun j => (size j).trans ?_
    calc
      L * k ^ 4 ≤ k * k ^ 4 := mul_le_mul_of_nonneg_right hL (by positivity)
      _ = k ^ 5 := by ring
      _ ≤ k ^ 6 := pow_le_pow_right₀ one (by decide)
  refine (lip _ two (columnError_nonneg _ _) height errors i j).trans (le_trans ?_ bound)
  apply mul_le_mul_of_nonneg_right _ (columnError_nonneg _ _)
  rw [pow_mul (k ^ 2 + 1) 3, show 6 = 2 * 3 from rfl, pow_mul k 2]
  exact pow_le_pow_left₀ (by positivity)
    (pow_le_pow_left₀ (sq_nonneg _) (le_add_of_nonneg_right zero_le_one) _) _

end ScalarSteps

namespace Coding.SmallColumns

private theorem eventually_pair_cost (B : Band) :
    ∀ᶠ k : ℝ in atTop, ∀ {w v t d : ℝ}, 0 ≤ d → w * t ≤ exp k → v * t ≤ exp k →
      d ≤ playbackError B k → w * (t * d) + v * (t * d) ≤ columnError B k := by
  filter_upwards [eventually_ordinaryError B 2, eventually_ge_atTop (1 : ℝ)] with k cost hk
  intro w v t d hd hw hv small
  have one {a : ℝ} (ha : a * t ≤ exp k) : a * (t * d) ≤ exp k * playbackError B k := by
    rw [← mul_assoc]
    exact mul_le_mul ha small hd (exp_pos k).le
  refine (add_le_add (one hw) (one hv)).trans ?_
  rw [← two_mul]
  have price : ordinaryError B k ≤ columnError B k := by
    unfold ordinaryError columnError
    rw [← mul_assoc, ← exp_add]
    exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith only [hk])) (exp_pos _).le
  exact le_trans (by simpa using cost) price

variable {F : Type} [Field F] [NumberField F] {V : FI}
  {θ : F} {p : Nat.Primes} {R : ℕ}

set_option maxHeartbeats 400000 in
/-- If the finite reads agree, the two full lifts agree to column
precision. This uses the slot budget at the given marking, with no
specialization of the shutter coordinate. -/
theorem eventually_stage_error (q : Pair V p θ R) (hR : 1 < R)
    (B : Band) (c : ℝ) {C : ℝ} (hC : 1 ≤ C) :
    ∀ᶠ k : ℝ in atTop, ∀ {α s : ℝ}, B.admits α s →
      ∀ {K : Type} [Field K] {ι : F →+* K} {b : Polynomials V q.β R}
        {T W : FI} {h d : ℕ} {sel v : Fin h → V.α} {anchor : Fin h} {a m : ℕ}
        {E : (FixedColumns.equations V T R).α → MvPolynomial V.α K} {x : V.α → PowerSeries F}
        (A : Table ι q b T W d hR sel v anchor a B m c k E x)
        (Y z : output V → ℂ), spin ∘ Y = z →
        (∀ j, j ≠ .inr 2 → ‖z j‖ ≤ exp (PhysicalTape.slotBudget V B k C true j)) →
        ‖z (.inr 2)‖ ≤ exp (-(k ^ s)) →
        let f := (parameters V T W hR sel anchor).layout (Request h d)
        let read := slotRead (V := V) R z R (code B true R R k).K
        ∀ left right : Option Bool,
          (∀ o i, read (A.physical.stage left o i) = read (A.physical.stage right o i)) →
          ∀ o i l, dist (coeff l (f.shape.lifts (A.physical.stage left) Y o i))
            (coeff l (f.shape.lifts (A.physical.stage right) Y o i)) ≤ columnError B k := by
  obtain ⟨G, hG, paid⟩ := PhysicalTape.eventually_ramp_envelope V B R
    (PhysicalRatios.degree (V := V) R (-1)) (PhysicalRatios.degree (V := V) R (difference q.fixed))
    c hC
  filter_upwards [paid, eventually_table_prefactor V B R hG, eventually_code_decay B R,
    eventually_pair_cost B, eventually_ge_atTop (1 : ℝ)] with k pay price cutoff cost hk
  intro α s adm K _ ι b T W h d sel v anchor a m E x A Y z hy slots small f read
    left right same o i l
  let D := (Fintype.card (output V) : ℝ) * ((⌈k ^ (4 * B.upper)⌉₊ : ℝ) * (G * ramp B k))
  have hg := mul_nonneg (zero_le_one.trans hG) (zero_le_one.trans (code.ramp_one B hk))
  have hD : 0 ≤ D := mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hg)
  have tail : 0 ≤ physicalTailCost R D := by unfold physicalTailCost; positivity
  have bound (w : Option Bool) :
      ‖A.physical.stage w o i‖ * physicalTailCost R D ≤ exp k := by
    cases w with
    | some b => exact price A b o i
    | none => exact (mul_le_mul_of_nonneg_right
        (A.physical.norm_common_le o i) tail).trans (price A false o i)
  have omitted := PhysicalTape.omitted_slot_bounds slots
  obtain ⟨fixed, other⟩ := pay adm
  have support (w : Option Bool) (u) (hu : u ∈ (A.physical.stage w o i).support) :
      (u.degree : ℝ) ≤ D ∧ 0 < u (.inr 2) ∧
        ‖monoEval u z‖ ≤ exp (-(k ^ s / 2 * u (.inr 2))) := by
    have hu' := A.physical.stage_support w (f.shape.support_subset _ o i hu)
    obtain ⟨cap, charge⟩ := other (w.getD false)
    exact ⟨A.playback_degree _ hk cap u hu',
      A.playback_decay _ z hk hC fixed charge slots omitted small u hu'⟩
  have both (u) (hu : u ∈ (A.physical.stage left o i).support ∪
      (A.physical.stage right o i).support) :
      (u.degree : ℝ) ≤ D ∧ 0 < u (.inr 2) ∧
        ‖monoEval u z‖ ≤ exp (-(k ^ s / 2 * u (.inr 2))) :=
    (Finset.mem_union.mp hu).elim (support left u) (support right u)
  obtain ⟨half, err⟩ := cutoff adm
  have eq (w : Option Bool) : coeff l (f.shape.lifts (A.physical.stage w) Y o i) =
      coeff l (lift R (A.physical.stage w o i) Y) :=
    congrArg (coeff l) (A.physical.lifts_stage w Y o i)
  rw [eq left, eq right]
  exact (physicalLift_pair (by omega : 0 < R) _ _ Y z hy (same o i)
    (zero_le_one.trans hk) hD half (fun u hu => (both u hu).1)
    (fun u hu => (both u hu).2) l).trans
    (cost (exp_pos _).le (bound left) (bound right) err)

set_option maxHeartbeats 400000 in
/-- Pojunction 174–189. The first flag keeps the shared columns when
the N terms enter at shutter value two. At the middle value the second
flag keeps those N terms when the equations enter. Both estimates hold
on the entire packed matrix before restricting to the test groups. -/
theorem eventually_switch_flags (q : Pair V p θ R) (hR : 1 < R)
    (B : Band) (c L : ℝ) {C ε : ℝ} (hC : 1 ≤ C) (hε : 0 < ε)
    (gap : ε < B.lower / 5) (T W : FI) {h : ℕ} (d : ℕ)
    (sel : Fin h → V.α) (anchor : Fin h) :
    ∀ᶠ k : ℝ in atTop, ∀ {α s : ℝ}, B.admits α s →
      ∀ {K : Type} [Field K] {ι : F →+* K} {b : Polynomials V q.β R}
        {v : Fin h → V.α} {a m : ℕ}
        {E : (FixedColumns.equations V T R).α → MvPolynomial V.α K} {x : V.α → PowerSeries F}
        (A : Table ι q b T W d hR sel v anchor a B m c k E x)
        (e : F →ₐ[ℚ] ℂ) (Y z : output V → ℂ), spin ∘ Y = z →
        z (.inl (.inr ())) = e q.β →
        Base (multiplier p ⌊ramp B k⌋₊ ^ m) (code B true R R k).H z →
        (∀ j, ‖Y j‖ ≤ L * k ^ 4) →
        (∀ j, j ≠ .inr 2 → ‖z j‖ ≤ exp (PhysicalTape.slotBudget V B k C true j)) →
        ‖z (.inr 2)‖ ≤ exp (-(k ^ s)) →
        let S := ((parameters V T W hR sel anchor).layout (Request h d)).shape
        (z (.inr 4) = 2 →
          S.Close (k ^ (1 + ε)) (S.flag A.physical.commonCode Y)
            (S.flag (A.physical.step false) Y)) ∧
        (z (.inr 4) = 1 + e θ - z (.inr 0) →
          S.Close (k ^ (1 + ε)) (S.flag (A.physical.step false) Y)
            (S.flag (A.physical.step true) Y)) := by
  let S := ((parameters V T W hR sel anchor).layout (Request h d)).shape
  filter_upwards [eventually_stage_error q hR B c hC,
    ScalarSteps.eventually_close_of_column S B L hε.le gap] with k stage close
  intro α s adm K _ ι b v a m E x A e Y z hy he base size slots small _
  have compare := stage adm A Y z hy slots small
  constructor
  · intro hw
    exact close size (compare none (some false) (A.slot_first_switch e he base le_rfl hw))
  · intro hw
    exact close size (compare (some false) (some true) (A.slot_second_switch e he base le_rfl hw))

end Coding.SmallColumns

end SectionConjecture.LogBound
