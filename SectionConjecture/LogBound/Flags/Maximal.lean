import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

/-!
# The maximal inequality in §23

Equation `eq:orbit` bounds the cost of imposing a condition on *every*
finite initial segment of the orbit. We work on the entire sample space
with a measure-preserving map (in the application, translation in the
independent torus coordinate, leaving the other data fixed).
-/

open Filter MeasureTheory Set Topology
open scoped Classical

namespace SectionConjecture.LogBound.Flags.Phases

noncomputable section

variable {Ω : Type*} {T : Ω → Ω} {F : Set Ω}

/-- Running maximum of the sums of `f` along orbit prefixes of length at most `n`,
including the empty prefix. -/
private def best (T : Ω → Ω) (f : Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => fun _ => 0
  | n + 1 => fun x => max 0 (f x + best T f n (T x))

private theorem best_nonneg (T : Ω → Ω) (f : Ω → ℝ) (n : ℕ) (x : Ω) :
    0 ≤ best T f n x := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact le_max_left _ _

private theorem best_mono (T : Ω → Ω) (f : Ω → ℝ) : Monotone (best T f) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero => exact best_nonneg T f 1
  | succ n ih =>
    exact fun x => max_le_max le_rfl (add_le_add le_rfl (ih (T x)))

private theorem sum_le_best (T : Ω → Ω) (f : Ω → ℝ) (n : ℕ) (x : Ω) :
    ∑ i : Fin n, f (T^[i.val] x) ≤ best T f n x := by
  induction n generalizing x with
  | zero => simp [best]
  | succ n ih =>
    rw [Fin.sum_univ_succ, best]
    simp only [Fin.val_zero, Function.iterate_zero_apply, Fin.val_succ,
      Function.iterate_succ_apply]
    exact le_max_of_le_right (add_le_add le_rfl (ih (T x)))

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

private theorem best_measurable (hT : Measurable T) {f : Ω → ℝ} (hf : Measurable f) (n : ℕ) :
    Measurable (best T f n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact measurable_const.sup (hf.add (ih.comp hT))

private theorem best_integrable (hT : MeasurePreserving T μ μ) {f : Ω → ℝ}
    (hf : Integrable f μ) (n : ℕ) : Integrable (best T f n) μ := by
  induction n with
  | zero => exact integrable_const _
  | succ n ih =>
    exact (integrable_const _).sup (hf.add ((hT.integrable_comp ih.aestronglyMeasurable).mpr ih))

omit [MeasurableSpace Ω] in
private theorem best_bound (T : Ω → Ω) (F : Set Ω) (τ : ℝ) (n : ℕ) (x : Ω) :
    let m := best T (fun z => F.indicator 1 z - τ) n
    m x + {z | 0 < m z}.indicator (fun _ => τ) x ≤ m (T x) + F.indicator 1 x := by
  intro m
  by_cases hx : 0 < m x
  · rw [indicator_of_mem (show x ∈ {z | 0 < m z} from hx)]
    have h : m x ≤ (F.indicator 1 x - τ) + m (T x) := by
      have hle := best_mono T (fun z => F.indicator 1 z - τ) (Nat.le_succ n) x
      rw [best] at hle
      exact (le_max_iff.mp hle).resolve_left hx.not_ge
    linarith
  · rw [indicator_of_notMem (show x ∉ {z | 0 < m z} from hx)]
    have hF : 0 ≤ F.indicator (1 : Ω → ℝ) x := by simp [indicator]; split <;> norm_num
    have hm : 0 ≤ m (T x) := best_nonneg _ _ _ _
    linarith

private theorem finite_estimate (hT : MeasurePreserving T μ μ) (hF : MeasurableSet F)
    (τ : ℝ) (n : ℕ) :
    μ.real {z | 0 < best T (fun x => F.indicator 1 x - τ) n z} * τ ≤ μ.real F := by
  let m := best T (fun z => F.indicator 1 z - τ) n
  have hM : Measurable m :=
    best_measurable hT.measurable ((measurable_one.indicator hF).sub measurable_const) _
  have hI : Integrable (F.indicator (1 : Ω → ℝ)) μ := (integrable_const _).indicator hF
  have hm : Integrable m μ := best_integrable hT (hI.sub (integrable_const τ)) _
  have hc : Integrable (fun x => m (T x)) μ := (hT.integrable_comp hm.aestronglyMeasurable).mpr hm
  have hs : MeasurableSet {z | 0 < m z} := measurableSet_lt measurable_const hM
  have hg := (integrable_const (μ := μ) τ).indicator hs
  have he : (∫ x, m (T x) ∂μ) = ∫ x, m x ∂μ := by
    rw [← integral_map hT.measurable.aemeasurable hM.aestronglyMeasurable, hT.map_eq]
  have h := integral_mono (hm.add hg) (hc.add hI) (best_bound T F τ n)
  simp only [Pi.add_apply] at h
  rw [integral_add hm hg, integral_add hc hI, he, integral_indicator_const _ hs,
    integral_indicator_one hF, smul_eq_mul] at h
  exact le_of_add_le_add_left h

/-- Points from which the running total of failures stays below the allowed
proportion on every initial segment (the complement of the event in `eq:orbit`). -/
def controlled (T : Ω → Ω) (F : Set Ω) (τ : ℝ) : Set Ω :=
  (⋃ n, {x | 0 < best T (fun z => F.indicator 1 z - τ) n x})ᶜ

/-- Measurability of the success bit in §23. -/
theorem measurableSet_controlled (hT : Measurable T) (hF : MeasurableSet F) (τ : ℝ) :
    MeasurableSet (controlled T F τ) := by
  refine (MeasurableSet.iUnion fun n => measurableSet_lt measurable_const ?_).compl
  exact best_measurable hT ((measurable_one.indicator hF).sub measurable_const) n

/-- Lemma 23.2 (`lem:orbit`), equation `eq:orbit`, multiplied by the threshold. -/
theorem maximal (hT : MeasurePreserving T μ μ) (hF : MeasurableSet F) (τ : ℝ) :
    μ.real (controlled T F τ)ᶜ * τ ≤ μ.real F := by
  let s (n : ℕ) := {x | 0 < best T (fun z => F.indicator 1 z - τ) n x}
  have hm : Monotone s := fun _ _ h _ hx => lt_of_lt_of_le hx (best_mono _ _ h _)
  have ht : Tendsto (fun n => μ.real (s n)) atTop (𝓝 (μ.real (⋃ n, s n))) :=
    (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp (tendsto_measure_iUnion_atTop hm)
  rw [controlled, compl_compl]
  exact le_of_tendsto (ht.mul_const τ) (Eventually.of_forall (finite_estimate hT hF τ))

omit [MeasurableSpace Ω] in
/-- The arithmetic count used in `Prefixes`. -/
theorem count {x : Ω} (hx : x ∈ controlled T F (1 / 2)) (N : ℕ) :
    (N : ℝ) / 2 ≤ ∑ i : Fin N, if T^[i.val] x ∉ F then (1 : ℝ) else 0 := by
  have h := sum_le_best T (fun z => F.indicator 1 z - 1 / 2) N x
  have he := h.trans (le_of_not_gt fun h => hx (mem_iUnion.mpr ⟨N, h⟩))
  have hf (z : Ω) : F.indicator (1 : Ω → ℝ) z - 1 / 2 =
      1 / 2 - (if z ∉ F then 1 else 0) := by
    by_cases hz : z ∈ F <;> simp [hz] <;> norm_num
  simp only [hf, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at he
  linarith

end

end SectionConjecture.LogBound.Flags.Phases
