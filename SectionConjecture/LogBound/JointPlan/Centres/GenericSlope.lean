import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.LiminfLimsup

/-!
# A point of bounded slope for a sequence of nonincreasing functions

The part of `Proof-GridProfiles` §5 (blueprint, #2332) that concerns ordinary functions, for the
generic limit of the exponent of §14, `trperiod.tex` 1176–1180. It has no nonstandard content.

* `upperEnv g`: the running supremum `sup_{x ≤ y ≤ 1} g y` of a function with values in `[0, 1]`;
  it is nonincreasing, at least `g`, and approximated by values of `g` on the right;
* `weighted G`: the sum `∑ 2^{-P-1} G P` of nonincreasing functions `G P` with values in `[0, 1]`,
  whose drops control those of each `G P` (`abs_sub_le_weighted`);
* `exists_slope`: let `T i` be nonincreasing functions with values in `[0, 1]` and `L` an
  ultrafilter. Every open interval contains a point `s` outside a given countable set and an integer
  `K` such that for every `σ i → s` along `L` there are errors `e i → 0` along `L` with
  `|T i x - T i (σ i)| ≤ K |x - σ i| + e i` for all `x`.

The blueprint finds `s` by a covering argument. Here `s` is a point where the limit of the `T i`
along `L`, a monotone function, is differentiable; almost every point is one, by Lebesgue's theorem.
-/

namespace SectionConjecture.LogBound.GenericExponent

noncomputable section

open Filter Topology Set

/-! ### Running suprema -/

/-- The running supremum of `g` over `[x, 1]`, for a function `g` with values in `[0, 1]`. -/
def upperEnv (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  ⨆ y : Icc (0 : ℝ) 1, if x ≤ y then g y else 0

section Env

variable {g : ℝ → ℝ} (hg : ∀ x, g x ∈ Icc (0 : ℝ) 1)
include hg

private theorem ite_mem (x y : ℝ) : (if x ≤ y then g y else 0) ∈ Icc (0 : ℝ) 1 := by
  split_ifs
  · exact hg y
  · exact ⟨le_rfl, zero_le_one⟩

private theorem bdd (x : ℝ) : BddAbove (range fun y : Icc (0 : ℝ) 1 => if x ≤ y then g y else 0) :=
  ⟨1, by rintro _ ⟨y, rfl⟩; exact (ite_mem hg x y).2⟩

theorem upperEnv_mem (x : ℝ) : upperEnv g x ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.iSup_nonneg fun y => (ite_mem hg x y).1, ciSup_le fun y => (ite_mem hg x y).2⟩

theorem upperEnv_antitone : Antitone (upperEnv g) := by
  intro x x' h
  refine ciSup_mono (bdd hg x) fun y => ?_
  by_cases hy : x' ≤ y
  · simp [hy, h.trans hy]
  · simpa [hy] using (ite_mem hg x y).1

theorem le_upperEnv {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : g x ≤ upperEnv g x := by
  simpa [upperEnv] using le_ciSup (bdd hg x) ⟨x, hx⟩

theorem exists_upperEnv_le {x ε : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hε : 0 < ε) :
    ∃ y ∈ Icc (0 : ℝ) 1, x ≤ y ∧ upperEnv g x ≤ g y + ε := by
  obtain ⟨y, hy⟩ := exists_lt_of_lt_ciSup (show upperEnv g x - ε < upperEnv g x by linarith)
  by_cases h : x ≤ y
  · rw [ite_eq_left h] at hy
    exact ⟨y, y.2, h, by linarith⟩
  · rw [ite_eq_right h] at hy
    exact ⟨x, hx, le_rfl, by linarith [(hg x).1]⟩

end Env

/-! ### Weighted sums -/

/-- The weighted sum `∑ 2^{-P-1} G P x`. -/
def weighted (G : ℕ → ℝ → ℝ) (x : ℝ) : ℝ := ∑' P, (1 / 2 : ℝ) ^ (P + 1) * G P x

section Weighted

variable {G : ℕ → ℝ → ℝ} (hG : ∀ P x, G P x ∈ Icc (0 : ℝ) 1) (hanti : ∀ P, Antitone (G P))

private theorem hasSum_weights : HasSum (fun P : ℕ => (1 / 2 : ℝ) ^ (P + 1)) 1 := by
  simpa [pow_succ, div_eq_mul_inv, mul_comm] using hasSum_geometric_two' 1

include hG in
private theorem summable_weighted (x : ℝ) : Summable fun P => (1 / 2 : ℝ) ^ (P + 1) * G P x :=
  hasSum_weights.summable.of_nonneg_of_le (fun P => mul_nonneg (by positivity) (hG P x).1)
    fun P => mul_le_of_le_one_right (by positivity) (hG P x).2

include hG in
theorem weighted_mem (x : ℝ) : weighted G x ∈ Icc (0 : ℝ) 1 := by
  refine ⟨tsum_nonneg fun P => mul_nonneg (by positivity) (hG P x).1, ?_⟩
  rw [← hasSum_weights.tsum_eq]
  exact (summable_weighted hG x).tsum_le_tsum
    (fun P => mul_le_of_le_one_right (by positivity) (hG P x).2) hasSum_weights.summable

include hG hanti

theorem weighted_antitone : Antitone (weighted G) := fun x y h =>
  (summable_weighted hG y).tsum_le_tsum
    (fun P => mul_le_mul_of_nonneg_left (hanti P h) (by positivity)) (summable_weighted hG x)

/-- The drop of each function is controlled by that of the weighted sum. -/
theorem abs_sub_le_weighted (P : ℕ) (x y : ℝ) :
    |G P x - G P y| ≤ 2 ^ (P + 1) * |weighted G x - weighted G y| := by
  wlog h : x ≤ y generalizing x y
  · rw [abs_sub_comm, abs_sub_comm (weighted G x)]
    exact this y x (le_of_not_ge h)
  have hs := (summable_weighted hG x).sub (summable_weighted hG y)
  have h₁ : (1 / 2 : ℝ) ^ (P + 1) * G P x - (1 / 2 : ℝ) ^ (P + 1) * G P y ≤
      weighted G x - weighted G y := by
    rw [weighted, weighted, ← (summable_weighted hG x).tsum_sub (summable_weighted hG y)]
    exact hs.le_tsum P fun Q _ => sub_nonneg.2
      (mul_le_mul_of_nonneg_left (hanti Q h) (by positivity))
  rw [abs_of_nonneg (sub_nonneg.2 (hanti P h)),
    abs_of_nonneg (sub_nonneg.2 (weighted_antitone hG hanti h))]
  calc G P x - G P y = 2 ^ (P + 1) *
        ((1 / 2 : ℝ) ^ (P + 1) * G P x - (1 / 2 : ℝ) ^ (P + 1) * G P y) := by
        rw [← mul_sub, ← mul_assoc, ← mul_pow]
        norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left h₁ (by positivity)

end Weighted

/-! ### The point of bounded slope -/

/-- A nonincreasing function with values in `[0, 1]` has, at some point `s` of every open interval
outside a given countable set, bounded difference quotients based at `s`. -/
theorem exists_bounded_slope {T : ℝ → ℝ} (hT : Antitone T) (h01 : ∀ x, T x ∈ Icc (0 : ℝ) 1)
    {a b : ℝ} (hab : a < b) {E : Set ℝ} (hE : E.Countable) :
    ∃ s ∈ Ioo a b, s ∉ E ∧ ∃ K : ℕ, 1 ≤ K ∧ ∀ x, |T x - T s| ≤ K * |x - s| := by
  have hd : ∀ᵐ x : ℝ, DifferentiableAt ℝ T x ∧ x ∉ E := by
    refine Filter.Eventually.and ?_ (hE.ae_notMem _)
    filter_upwards [hT.neg.ae_differentiableAt] with x hx
    simpa using hx.neg
  obtain ⟨s, ⟨hsT, hsE⟩, hs⟩ :=
    (MeasureTheory.Measure.dense_of_ae hd).exists_mem_open isOpen_Ioo (nonempty_Ioo.2 hab)
  obtain ⟨C, hC⟩ := hsT.isBigO_sub.bound
  obtain ⟨δ, hδ, hC⟩ := Metric.eventually_nhds_iff.1 hC
  obtain ⟨K, hK⟩ := exists_nat_ge (max C (max (1 / δ) 1))
  have hK₁ : C ≤ K := (le_max_left _ _).trans hK
  have hK₂ : 1 / δ ≤ K := (le_max_left _ _).trans ((le_max_right _ _).trans hK)
  have hK₃ : (1 : ℝ) ≤ K := (le_max_right _ _).trans ((le_max_right _ _).trans hK)
  refine ⟨s, hs, hsE, K, by exact_mod_cast hK₃, fun x => ?_⟩
  obtain h | h := lt_or_ge |x - s| δ
  · exact (by simpa using hC (by simpa [Real.dist_eq] using h) :
      |T x - T s| ≤ C * |x - s|).trans (mul_le_mul_of_nonneg_right hK₁ (abs_nonneg _))
  · calc |T x - T s| ≤ 1 := abs_sub_le_iff.2
          ⟨by linarith [(h01 x).2, (h01 s).1], by linarith [(h01 s).2, (h01 x).1]⟩
      _ = 1 / δ * δ := by field_simp
      _ ≤ _ := mul_le_mul hK₂ h hδ.le (by positivity)

variable {L : Ultrafilter ℕ} {T : ℕ → ℝ → ℝ} (hT : ∀ i, Antitone (T i))
  (h01 : ∀ i x, T i x ∈ Icc (0 : ℝ) 1)

include hT in
/-- Pointwise convergence of nonincreasing functions to a function of bounded slope at `s` is
uniform near `s`, up to the slope. -/
private theorem eventually_abs_sub_le {T₀ : ℝ → ℝ}
    (hlim : ∀ x, Tendsto (fun i => T i x) L (𝓝 (T₀ x))) {s : ℝ} {K : ℕ}
    (hK : ∀ x, |T₀ x - T₀ s| ≤ K * |x - s|) {σ : ℕ → ℝ} (hσ : Tendsto σ L (𝓝 s)) {h : ℝ}
    (hh : 0 < h) (hh1 : h ≤ 1) :
    ∀ᶠ i in (L : Filter ℕ), |σ i - s| < h ∧ ∀ x, |x - σ i| ≤ 1 →
      |T i x - T₀ s| ≤ K * |x - σ i| + (2 * K * h + h) := by
  obtain ⟨N, hN⟩ := exists_nat_ge (2 / h + 1)
  have hmesh : ∀ᶠ i in (L : Filter ℕ), ∀ j ∈ Icc (-(N : ℤ)) N,
      |T i (s + j * h) - T₀ (s + j * h)| < h :=
    (eventually_all_finite (finite_Icc _ _)).2 fun j _ => by
      simpa [Real.dist_eq] using Metric.tendsto_nhds.1 (hlim (s + j * h)) h hh
  filter_upwards [hmesh, (by simpa [Real.dist_eq] using Metric.tendsto_nhds.1 hσ h hh :
    ∀ᶠ i in (L : Filter ℕ), |σ i - s| < h)] with i hi hs
  refine ⟨hs, fun x hx => ?_⟩
  have hxs : |x - s| ≤ |x - σ i| + h := (abs_sub_le x (σ i) s).trans (by linarith)
  set j := ⌊(x - s) / h⌋
  have h₁ : (j : ℝ) * h ≤ x - s := (le_div_iff₀ hh).1 (Int.floor_le _)
  have h₂ : x - s < (j + 1) * h := (div_lt_iff₀ hh).1 (Int.lt_floor_add_one _)
  have hb : |(x - s) / h| ≤ 2 / h := by
    rw [abs_div, abs_of_pos hh]
    exact div_le_div_of_nonneg_right (by linarith) hh.le
  obtain ⟨hb₁, hb₂⟩ := abs_le.1 hb
  have hj₁ : (-(N : ℤ)) ≤ j := by
    rw [Int.le_floor]
    push_cast
    linarith
  have hj₂ : j + 1 ≤ N := by
    have : (j : ℝ) ≤ (x - s) / h := Int.floor_le _
    exact_mod_cast (by linarith : (j : ℝ) + 1 ≤ N)
  obtain ⟨-, a₁⟩ := abs_lt.1 (hi j ⟨hj₁, by omega⟩)
  obtain ⟨a₂, -⟩ := abs_lt.1 (hi (j + 1) ⟨by omega, hj₂⟩)
  have b₁ := (abs_le.1 (hK (s + j * h))).2
  have b₂ := (abs_le.1 (hK (s + (j + 1 : ℤ) * h))).1
  push_cast at a₂ b₂
  have m₁ := hT i (show s + j * h ≤ x by linarith)
  have m₂ := hT i (show x ≤ s + (j + 1) * h by linarith)
  have hx' := abs_le.1 (le_refl |x - s|)
  have c₁ : |s + j * h - s| ≤ |x - σ i| + 2 * h :=
    abs_le.2 ⟨by nlinarith [hx'.1], by nlinarith [hx'.2]⟩
  have c₂ : |s + (j + 1) * h - s| ≤ |x - σ i| + 2 * h :=
    abs_le.2 ⟨by nlinarith [hx'.1], by nlinarith [hx'.2]⟩
  have d₁ := mul_le_mul_of_nonneg_left c₁ (Nat.cast_nonneg (α := ℝ) K)
  have d₂ := mul_le_mul_of_nonneg_left c₂ (Nat.cast_nonneg (α := ℝ) K)
  exact abs_le.2 ⟨by nlinarith, by nlinarith⟩

include hT h01 in
/-- **A point of uniformly bounded slope** (`Proof-GridProfiles` §5, "Selecting one exponent and
one error"). For nonincreasing functions `T i` with values in `[0, 1]` and an ultrafilter `L`, every
open interval contains a point `s`, outside a given countable set, and an integer `K` such that
along every sequence `σ i → s` the functions have slope at most `K` based at `σ i`, up to a uniform
error tending to zero. -/
theorem exists_slope {a b : ℝ} (hab : a < b) {E : Set ℝ} (hE : E.Countable) :
    ∃ s ∈ Ioo a b, s ∉ E ∧ ∃ K : ℕ, ∀ σ : ℕ → ℝ, Tendsto σ L (𝓝 s) →
      ∃ e : ℕ → ℝ, Tendsto e L (𝓝 0) ∧
        ∀ i x, |T i x - T i (σ i)| ≤ K * |x - σ i| + e i := by
  have hex (x : ℝ) : ∃ l ∈ Icc (0 : ℝ) 1, Tendsto (fun i => T i x) L (𝓝 l) :=
    isCompact_Icc.ultrafilter_le_nhds (L.map fun i => T i x)
      (le_principal_iff.2 (mem_map.2 (Eventually.of_forall fun i => h01 i x)))
  choose T₀ h₀ hlim using hex
  have hT₀ : Antitone T₀ := fun x y h =>
    le_of_tendsto_of_tendsto' (hlim y) (hlim x) fun i => hT i h
  obtain ⟨s, hs, hsE, K, hK1, hK⟩ := exists_bounded_slope hT₀ h₀ hab hE
  refine ⟨s, hs, hsE, K, fun σ hσ => ?_⟩
  let e (i : ℕ) : ℝ := ⨆ x, (|T i x - T i (σ i)| - K * |x - σ i|)
  have hle1 (i : ℕ) (x : ℝ) : |T i x - T i (σ i)| ≤ 1 := abs_sub_le_iff.2
    ⟨by linarith [(h01 i x).2, (h01 i (σ i)).1], by linarith [(h01 i x).1, (h01 i (σ i)).2]⟩
  have hbdd (i : ℕ) : BddAbove (range fun x => |T i x - T i (σ i)| - K * |x - σ i|) :=
    ⟨1, by
      rintro _ ⟨x, rfl⟩
      have : (0 : ℝ) ≤ K * |x - σ i| := by positivity
      linarith [hle1 i x]⟩
  have he0 (i : ℕ) : 0 ≤ e i := by simpa using le_ciSup (hbdd i) (σ i)
  refine ⟨e, ?_, fun i x => by linarith [le_ciSup (hbdd i) x]⟩
  rw [Metric.tendsto_nhds]
  intro η hη
  have hK1' : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  let h := min 1 (η / (8 * K + 4))
  have hh : 0 < h := lt_min one_pos (by positivity)
  have hhη : (8 * K + 4) * h ≤ η := by
    have := min_le_right 1 (η / (8 * K + 4))
    rwa [le_div_iff₀' (by positivity)] at this
  filter_upwards [eventually_abs_sub_le hT hlim hK hσ hh (min_le_left _ _)] with i hi
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (he0 i)]
  refine lt_of_le_of_lt (ciSup_le fun x => ?_) (half_lt_self hη)
  obtain hx | hx := le_total |x - σ i| 1
  · have h₁ := hi.2 x hx
    have h₂ := hi.2 (σ i) (by simp)
    rw [sub_self, abs_zero, mul_zero, zero_add] at h₂
    have h₃ := abs_sub_le (T i x) (T₀ s) (T i (σ i))
    rw [abs_sub_comm (T₀ s)] at h₃
    nlinarith
  · nlinarith [hle1 i x]

end

end SectionConjecture.LogBound.GenericExponent
