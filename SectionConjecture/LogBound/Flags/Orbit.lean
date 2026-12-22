import SectionConjecture.LogBound.Flags.Passage
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# A single private phase in §23 (`lem:orbit`)

At a successful replica one has an orbit indexed by i and a cloud
ultrafilter on b. The arithmetic tests give a lower bound on successes
on each finite initial segment of the orbit. The geometric tests are
chosen *after* the ultrafilter and give small means along the orbit.

We use the mean of the sum of the normalized squared errors, so only
one sufficiently long initial segment is needed. No measurability of
the geometric list as a function of the cloud data is required.
-/

open Filter Topology
open scoped Classical

namespace SectionConjecture.LogBound.Flags

noncomputable section

/-- Arithmetic part of the final step in the proof of Lemma 23.2
(`lem:orbit`), with failure threshold one half. `ok b i` is success
at cloud index b and orbit position i. -/
def Prefixes (U : Ultrafilter ℕ) (ok : ℕ → ℕ → Prop) : Prop :=
  ∀ N : ℕ, ∀ᶠ b in U,
    (N : ℝ) / 2 ≤ ∑ i : Fin N, if ok b i then (1 : ℝ) else 0

/-- The finite geometric tests on an equidistributed orbit. The
costs are squared errors divided by squared allowances, averaged
over the required markings before testing. The limit of each mean
is its integral over the phase torus. -/
structure Errors where
  n : ℕ
  cost : Fin n → ℕ → ℝ
  nonneg : ∀ a i, 0 ≤ cost a i
  mean : Fin n → ℝ
  average : ∀ a, Tendsto (fun N : ℕ => (∑ i : Fin N, cost a i) / N)
    atTop (𝓝 (mean a))
  small : ∑ a, mean a < 1 / 2

namespace Errors

variable (e : Errors)

/-- The joint Markov estimate of §23 on one finite orbit segment. -/
theorem segment : ∃ N : ℕ, (∑ i : Fin N, ∑ a, e.cost a i) < (N : ℝ) / 2 := by
  have h := tendsto_finsetSum Finset.univ (fun a _ => e.average a)
  obtain ⟨N, hn, ht⟩ := ((eventually_gt_atTop 0).and (h.eventually_lt_const e.small)).exists
  rw [← Finset.sum_div, div_lt_iff₀ (by positivity), Finset.sum_comm] at ht
  exact ⟨N, by simpa only [div_eq_mul_inv, one_mul, mul_comm] using ht⟩

/-- Fix one phase before selecting the cloud indices. Existence of
a possibly different good phase at every index would not suffice. -/
theorem fixed {U : Ultrafilter ℕ} {ok : ℕ → ℕ → Prop} (hp : Prefixes U ok) :
    ∃ i, (∀ a, e.cost a i < 1) ∧ ∀ᶠ b in U, ok b i := by
  obtain ⟨N, hN⟩ := e.segment
  have good : ∀ᶠ b in U, ∃ i : Fin N, (∀ a, e.cost a i < 1) ∧ ok b i := by
    filter_upwards [hp N] with b hb
    by_contra! h
    apply (hN.trans_le hb).not_ge
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs with hi
    · by_contra! ht
      apply h i _ hi
      intro a
      exact lt_of_le_of_lt
        (Finset.single_le_sum (fun a _ => e.nonneg a i) (Finset.mem_univ a)) ht
    · exact Finset.sum_nonneg fun a _ => e.nonneg a i
  obtain ⟨i, hi⟩ := frequently_exists.mp good.frequently
  exact ⟨i, hi.exists.choose_spec.1, Ultrafilter.frequently_iff_eventually.mp
    (hi.mono fun _ h => h.2)⟩

end Errors

end
end SectionConjecture.LogBound.Flags
