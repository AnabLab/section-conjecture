import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Integer scales for the marked sheets

§11 before (11.1) (`eq:scaledbounds`) and §23.8. Take a subsequence
of the suitable centres. The factorial controlling the denominators
can grow more slowly than the cutoff in §11. For each fixed factorial
the floor costs a relative error tending to zero. Diagonal extraction
keeps that limit and imposes the desired divisibilities.
-/

open Filter Topology

namespace SectionConjecture.LogBound.Scales

noncomputable section

/-- Integer k on a subsequence of K, with every retained denominator
dividing the exponent of k. P specifies the good centres. -/
structure Rounded (K : ℕ → ℕ) (α : ℝ) (P : ℕ → Prop) where
  index : ℕ → ℕ
  asc : StrictMono index
  good : ∀ i, P (index i)
  depth : ℕ → ℕ
  grows : StrictMono depth
  size : ∀ i, ((depth i).factorial : ℝ) ^ 2 ≤ Real.log (K (index i))
  k : ℕ → ℕ
  increasing : StrictMono k
  formula : ∀ i, k i =
    ⌊(K (index i) : ℝ) ^ (α / (depth i).factorial)⌋₊ ^ (depth i).factorial
  ratio : Tendsto (fun i => (k i : ℝ) / (K (index i) : ℝ) ^ α) atTop (𝓝 1)

namespace Rounded

variable {K : ℕ → ℕ} {α : ℝ} {P : ℕ → Prop}

private theorem fixed_power (hK : Tendsto K atTop atTop) (hα : 0 < α) (d : ℕ) (hd : 0 < d) :
    Tendsto (fun i => (⌊(K i : ℝ) ^ (α / d)⌋₊ : ℝ) ^ d / (K i : ℝ) ^ α)
      atTop (𝓝 1) := by
  have ht := (tendsto_rpow_atTop (by positivity : 0 < α / (d : ℝ))).comp
    (tendsto_natCast_atTop_atTop.comp hK)
  have he := (tendsto_nat_floor_div_atTop.comp ht).pow d
  rw [one_pow] at he
  refine he.congr' (.of_forall fun i => ?_)
  dsimp only [Function.comp_apply]
  rw [div_pow, ← Real.rpow_mul_natCast (by positivity),
    div_mul_cancel₀ _ (by positivity : (d : ℝ) ≠ 0)]

/-- Rounding is compatible with a merely frequent projection. The
returned scale sequence is strictly increasing, so the hot length
estimates may use the original integer scale as index. -/
theorem choose (hK : Tendsto K atTop atTop) (hα : 0 < α) (hp : ∃ᶠ j in atTop, P j) :
    Nonempty (Rounded K α P) := by
  let root (n j : ℕ) := ⌊(K j : ℝ) ^ (α / n.factorial)⌋₊
  let k (n j : ℕ) := root n j ^ n.factorial
  have hk : Tendsto (fun i => (K i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hK
  have he (n : ℕ) : ∃ᶠ j in atTop, P j ∧ (n.factorial : ℝ) ^ 2 ≤ Real.log (K j) ∧
      dist ((k n j : ℝ) / (K j : ℝ) ^ α) 1 < 1 / ((n : ℝ) + 1) := by
    have hl := (Real.tendsto_log_atTop.comp hk).eventually_ge_atTop ((n.factorial : ℝ) ^ 2)
    have hr := Metric.tendsto_nhds.mp (fixed_power hK hα _ (Nat.factorial_pos n))
      (1 / ((n : ℝ) + 1)) (by positivity)
    refine hp.and_eventually ((hl.and hr).mono fun j hj => ⟨hj.1, ?_⟩)
    simpa only [k, root, Nat.cast_pow] using hj.2
  obtain ⟨f, hf, hh⟩ := extraction_forall_of_frequently he
  let t := fun n => k n (f n)
  have hr : Tendsto (fun n => (t n : ℝ) / (K (f n) : ℝ) ^ α) atTop (𝓝 1) :=
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
      (fun n => (hh n).2.2.le) tendsto_one_div_add_atTop_nhds_zero_nat)
  have ht : Tendsto t atTop atTop := by
    have hu : Tendsto (fun n => (K (f n) : ℝ) ^ α) atTop atTop :=
      (tendsto_rpow_atTop hα).comp (hk.comp hf.tendsto_atTop)
    apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
    refine (hr.pos_mul_atTop zero_lt_one hu).congr' ?_
    filter_upwards [hu.eventually (eventually_gt_atTop 0)] with n hn using
      div_mul_cancel₀ _ hn.ne'
  obtain ⟨g, hg, htg⟩ := strictMono_subseq_of_tendsto_atTop ht
  exact ⟨⟨f ∘ g, hf.comp hg, fun i => (hh (g i)).1, g, hg, fun i => (hh (g i)).2.1,
    t ∘ g, htg, fun _ => rfl, hr.comp hg.tendsto_atTop⟩⟩

variable (u : Rounded K α P)

/-- Every retained nonnegative rational power is literally an integer.
The denominator may vary with the scale. -/
theorem integral (i a b : ℕ) (hb : 0 < b) (hd : b ≤ u.depth i) :
    ∃ m : ℕ, (u.k i : ℝ) ^ ((a : ℝ) / b) = (m : ℝ) := by
  let r := ⌊(K (u.index i) : ℝ) ^ (α / (u.depth i).factorial)⌋₊
  obtain ⟨q, hq⟩ := Nat.dvd_factorial hb hd
  refine ⟨r ^ (q * a), ?_⟩
  have he : u.k i = r ^ (u.depth i).factorial := u.formula i
  rw [he, Nat.cast_pow, ← Real.rpow_natCast_mul (by positivity), hq, Nat.cast_mul,
    Nat.cast_pow, ← Real.rpow_natCast, Nat.cast_mul]
  congr 1
  field_simp

/-- The upper estimate in §11, before deleting small indices. -/
theorem upper (i : ℕ) : (u.k i : ℝ) ≤ (K (u.index i) : ℝ) ^ α := by
  have hn : ((u.depth i).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [u.formula i, Nat.cast_pow]
  refine (pow_le_pow_left₀ (by positivity) (Nat.floor_le (by positivity)) _).trans_eq ?_
  rw [← Real.rpow_mul_natCast (by positivity), div_mul_cancel₀ _ hn]

/-- The weaker lower estimate suffices to preserve all subpower
bounds under this change of scales. -/
theorem lower (hK : Tendsto K atTop atTop) (hα : 0 < α) :
    ∀ᶠ i in atTop, (K (u.index i) : ℝ) ^ (α / 2) ≤ (u.k i : ℝ) := by
  have ht : Tendsto (fun i => (K (u.index i) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (hK.comp u.asc.tendsto_atTop)
  have hu := u.ratio.pos_mul_atTop zero_lt_one
    ((tendsto_rpow_atTop (half_pos hα)).comp ht)
  filter_upwards [hu.eventually_ge_atTop 1, ht.eventually (eventually_gt_atTop 0)] with i hi hx
  let x := (K (u.index i) : ℝ)
  have he : x ^ α = (x ^ (α / 2)) ^ 2 := by
    rw [sq, ← Real.rpow_add hx, add_halves]
  have hp : 0 < x ^ (α / 2) := Real.rpow_pos_of_pos hx _
  change 1 ≤ (u.k i : ℝ) / x ^ α * x ^ (α / 2) at hi
  rw [he, sq, div_mul_eq_div_div, div_mul_cancel₀ _ hp.ne', one_le_div hp] at hi
  exact hi

/-- Transfer a subpower bound, including the Kummer index, from K to k. -/
theorem subpower (hK : Tendsto K atTop atTop) (hα : 0 < α)
    {v : ℕ → ℝ} (hv : ∀ ε > (0 : ℝ), ∀ᶠ i in atTop, v i ≤ (K i : ℝ) ^ ε)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in atTop, v (u.index i) ≤ (u.k i : ℝ) ^ ε := by
  filter_upwards [u.lower hK hα, u.asc.tendsto_atTop.eventually
    (hv (α / 2 * ε) (by positivity))] with i hl hi
  rw [Real.rpow_mul (by positivity)] at hi
  exact hi.trans (Real.rpow_le_rpow (by positivity) hl hε.le)

end Rounded
end
end SectionConjecture.LogBound.Scales
