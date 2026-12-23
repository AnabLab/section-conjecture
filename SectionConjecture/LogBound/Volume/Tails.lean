import SectionConjecture.LogBound.Volume.Means
import OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice.TailDecay

/-!
# One signal cutoff for all operands of a fixed presentation

Lemma 22.1 (`lem:compile5`) and [S, lines 7111–7135]. The
bounds are independent of the particular wires, scales, lifts
and windows. Combine them on bounded links and through the two
directed tails of a fixed finite chain.
-/

open OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice
open MeasureTheory Set Filter Topology

namespace SectionConjecture.LogBound.Volume

noncomputable section

open Flags

/-- A uniform bound on normalized directed tails past a fixed
threshold. The threshold and bound are in signal units. -/
structure Decay where
  start : ℝ
  bound : ℝ → ℝ
  small : Tendsto bound atTop (𝓝 0)

variable {X : Type*} [Lattice X] [Book X] {R C : ℝ}
variable {x y z : X} {a b : Decay}

namespace Decay

/-- One directed inequality. -/
def Controls (a : Decay) (R : ℝ) (x y : X) : Prop :=
  ∀ M, a.start ≤ M → tail x y (R * M) / R ≤ a.bound M

/-- A relative law supported in a bounded strip. -/
def strip (C : ℝ) : Decay where
  start := C
  bound _ := 0
  small := tendsto_const_nhds

/-- A shift in the order bounds the support of the corresponding relative law. -/
theorem of_le (hR : 0 < R) (h : y ≤ shift x (R * C)) : (strip C).Controls R x y := by
  intro M hM
  have e := tail_zero_of_le (h.trans (shift_mono_right x
    (mul_le_mul_of_nonneg_left (show C ≤ M from hM) hR.le)))
  rw [tail_shift_left, zero_add] at e
  rw [e, zero_div]
  exact le_rfl

/-- The exponential bound obtained by integration of a common
upper bound for the calls. -/
def exponential (hC : 0 < C) : Decay where
  start := 0
  bound M := Real.sqrt (4 * C^2 * Real.exp (-M / C))
  small := by
    have ht : Tendsto (fun x : ℝ => C⁻¹ * x) atTop atTop :=
      tendsto_id.const_mul_atTop (inv_pos.mpr hC)
    have hm := (Real.tendsto_exp_neg_atTop_nhds_zero.comp ht).const_mul (4 * C ^ 2)
    simpa only [Function.comp_def, ← div_eq_inv_mul, ← neg_div, mul_zero,
      Real.sqrt_zero] using hm.sqrt

variable [Light X]

/-- Transfer a raw exponential estimate at scale R times C into
a bound depending only on C. -/
theorem of_call (hR : 0 < R) (hC : 0 < C)
    (h : ∀ q, 0 ≤ q → call x y q ≤ 2 * (R * C) * Real.exp (-q / (R * C))) :
    (exponential hC).Controls R x y := by
  intro M hM
  have h0 : 0 ≤ M := hM
  have he := decay_tail_sq (mul_pos hR hC) h (mul_nonneg hR.le h0)
  apply Real.le_sqrt_of_sq_le
  rw [div_pow, div_le_iff₀ (by positivity : 0 < R ^ 2)]
  refine he.trans_eq ?_
  rw [← mul_neg, mul_div_mul_left _ _ hR.ne']
  ring

/-- A concatenation of two controlled links. -/
def join (a b : Decay) : Decay where
  start := 2 * max a.start b.start
  bound M := a.bound (M / 2) + b.bound (M / 2)
  small := by
    have ht : Tendsto (fun x : ℝ => x / 2) atTop atTop := by
      simp_rw [div_eq_inv_mul]
      exact tendsto_id.const_mul_atTop (by norm_num)
    simpa only [Function.comp_apply, zero_add] using (a.small.comp ht).add (b.small.comp ht)

/-- Split the threshold equally, then use the triangle inequality for the tails. -/
theorem Controls.trans (ha : a.Controls R x y) (hb : b.Controls R y z) (hR : 0 < R) :
    (a.join b).Controls R x z := by
  intro M hM
  have h : max a.start b.start ≤ M / 2 := by
    change 2 * max a.start b.start ≤ M at hM
    linarith
  obtain ⟨h₁, h₂⟩ := max_le_iff.mp h
  have ht := tail_triangle x y z (R * (M / 2)) (R * (M / 2))
  rw [show R * (M / 2) + R * (M / 2) = R * M by ring] at ht
  refine (div_le_div_of_nonneg_right ht hR.le).trans ?_
  rw [add_div]
  exact add_le_add (ha _ h₁) (hb _ h₂)

/-- Both ends of the wire comparison in Lemma 22.1 can use
the same bound. Between them the scaled singular values, or
elementary divisors, give a strip estimate. -/
theorem gate {w : X} (hR : 0 < R)
    (h₁ : a.Controls R x y) (h₂ : z ≤ shift y (R * C)) (h₃ : a.Controls R z w) :
    ((a.join (strip C)).join a).Controls R x w :=
  (h₁.trans (of_le hR h₂) hR).trans h₃ hR

/-- A numerical cutoff chosen on the list of bounds, before the
number of windows or the labels of the receiver are known. -/
theorem cutoff {ι : Type*} [Finite ι] (A : ι → Decay) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ j, (A j).start ≤ M ∧ (A j).bound M ^ 2 ≤ 2 * ε := by
  have h : ∀ᶠ M : ℝ in atTop, ∀ j, (A j).start ≤ M ∧ (A j).bound M ^ 2 ≤ 2 * ε := by
    refine eventually_all.mpr fun j => (eventually_ge_atTop _).and ?_
    have ht := (A j).small.pow 2
    rw [zero_pow (by decide : (2 : ℕ) ≠ 0)] at ht
    exact ht.eventually_le_const (by positivity)
  exact ((eventually_gt_atTop 0).and h).exists

end Decay

end
end SectionConjecture.LogBound.Volume
