import SectionConjecture.LogBound.Ranks.Cuts
import Mathlib.GroupTheory.Index
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The digit intervals in Theorem 17.4 (`thm:short`)

Take subgroups of the *whole* raw register at each scale. At a digit
cut the projection exists only on the upper subgroup Uⱼ. Its kernel
carries the higher digits and all of I, including the presentation
kernel. The width may vary, and no inverse to evaluation is used.
-/

open Filter Topology

namespace SectionConjecture.LogBound.Ranks

noncomputable section

/-- Sequences of subgroups of the first register in §16 (`sec:merge`). -/
abbrev Restrictions (A : ℕ → Type) [∀ k, AddCommGroup (A k)] :=
  ∀ k, AddSubgroup (A k)

variable {A : ℕ → Type} [∀ k, AddCommGroup (A k)] {l : Filter ℕ}
  {h d j : ℕ} {a : Readings h d (Restrictions A)}

/-- The hot upper bound at the end of §15 (`sec:metric`), in the
normalization r = log k. Only quotients whose lengths converge
along the given filter are needed. -/
def Hot (l : Filter ℕ) (m : Restrictions A → ℝ) : Prop :=
  ∀ X Y, X ≤ Y → ∀ b : ℝ,
    Tendsto (fun k : ℕ => Real.log ((X k).relIndex (Y k) : ℝ) / Real.log k) l (𝓝 b) →
      m Y ≤ m X + b

/-- Theorem 17.4, bounded index contributes zero in the limit.
There is no rate requirement on the lengths of the intervals. -/
theorem Hot.bounded [∀ k, Finite (A k)] {m : Restrictions A → ℝ}
    (hot : Hot l m) (hl : l ≤ atTop) {X Y : Restrictions A} (hXY : X ≤ Y)
    {N : ℕ} (hN : ∀ k, (X k).relIndex (Y k) ≤ N) : m Y ≤ m X := by
  rw [← add_zero (m X)]
  apply hot X Y hXY
  have ht : Tendsto (fun k : ℕ => Real.log k) l atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).mono_left hl
  have hi (k : ℕ) : 1 ≤ ((X k).relIndex (Y k) : ℝ) := by
    exact_mod_cast Nat.pos_of_dvd_of_pos ((X k).relIndex_dvd_card (Y k)) Nat.card_pos
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (ht.const_div_atTop (Real.log N)) ?_ ?_
  · exact (ht.eventually (eventually_ge_atTop 0)).mono fun k hk =>
      div_nonneg (Real.log_nonneg (hi k)) hk
  · filter_upwards [ht.eventually (eventually_ge_atTop 0)] with k hk
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (zero_lt_one.trans_le (hi k)) (by exact_mod_cast hN k)) hk

/-- One projection to the polynomial coefficients of the interval,
in the falling factorial basis used by `evaluation`. Both identities
are in the raw first register. -/
structure Interval (a : Readings h d (Restrictions A)) (j : ℕ) where
  width : ℕ → ℕ
  digit : ∀ k, a.U j k →+ Block h d (width k)
  next : ∀ k, (digit k).ker.map (a.U j k).subtype = a.U (j+1) k
  evaluate : ∀ ν k, ((test ν (width k)).comap (digit k)).map (a.U j k).subtype = a.D j ν k

namespace Interval

variable (i : Interval a j)

/-- Pull back a family of coefficient subgroups before forgetting
the condition of membership in Uⱼ. -/
def pull (S : Tests h d) : Restrictions A :=
  fun k => ((S (i.width k)).comap (i.digit k)).map (a.U j k).subtype

theorem top : i.pull ⊤ = a.U j := by
  funext k
  simp only [pull, Pi.top_apply, AddSubgroup.comap_top, AddSubgroup.map_top,
    AddSubgroup.range_subtype]

theorem bot : i.pull ⊥ = a.U (j+1) := by
  funext k
  simpa only [pull, Pi.bot_apply, AddMonoidHom.comap_bot] using i.next k

theorem inf (S T : Tests h d) : i.pull (S ⊓ T) = i.pull S ⊓ i.pull T := by
  funext k
  simp only [pull, Pi.inf_apply, AddSubgroup.comap_inf]
  exact AddSubgroup.map_inf _ _ _ (a.U j k).subtype_injective

theorem index_le (S : Tests h d) (k : ℕ) :
    (i.pull ⊥ k).relIndex (i.pull S k) ≤ Nat.card (S (i.width k)) := by
  simp only [pull, Pi.bot_apply, AddMonoidHom.comap_bot,
    AddSubgroup.relIndex_map_map_of_injective _ _ (a.U j k).subtype_injective,
    AddSubgroup.relIndex_ker]
  exact AddSubgroup.card_le_of_le (AddSubgroup.map_comap_le _ _)

/-- The cut used in Theorem 17.4 (`thm:short`). The relative
index is bounded by the cardinality of the coefficient subgroup
even if the projection to the block is not onto. -/
def cut [∀ k, Finite (A k)] (hl : l ≤ atTop) (hot : Hot l a.m) : Cut a j where
  pull := i.pull
  top := i.top
  bot := i.bot
  inf := i.inf
  eval ν := funext (i.evaluate ν)
  hot := by
    rintro S ⟨N, hN⟩
    have h : i.pull ⊥ ≤ i.pull S := by rw [← inf_eq_left, ← i.inf, bot_inf_eq]
    exact hot.bounded hl h fun k => (i.index_le S k).trans (hN _)

end Interval

end
end SectionConjecture.LogBound.Ranks
