import SectionConjecture.LogBound.Active.Worlds

/-!
# Returning from the grids to a filter on ordinary indices

We use an outer filter because a transferred statement about a given
standard subgroup sequence need only hold in sufficiently good worlds.
There is one filter on ordinary indices, independent of the subgroup,
as needed in §15 (`sec:metric`).
-/

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence.PeriodBounds
open Nonstandard Grid Transport Availability
open Filter Topology

namespace SectionConjecture.LogBound.Active.Stage

noncomputable section

variable {u v : ℕ → ℕ} {c : ℕ}
variable {U : Filter (Stage u v c)} (hU : Tendsto Stage.world U World.good)

/-- A test on a standard sequence at the selected internal index. -/
def test [M : World] (s : Set ℕ) (i : ★ ℕ) : Prop := ☆(i ∈ s)

private theorem all_test : ∀ᵂ M, ∀ i : ★ ℕ, test Set.univ i := by
  eventually M =>
  intro i
  unfold test
  transfer
  trivial

private theorem no_test : ∀ᵂ M, ∀ i : ★ ℕ, ¬ test ∅ i := by
  eventually M =>
  intro i
  unfold test
  transfer
  simp

private theorem stronger {s t : Set ℕ} (h : s ⊆ t) :
    ∀ᵂ M, ∀ i : ★ ℕ, test s i → test t i := by
  eventually M =>
  intro i a
  unfold test at *
  transfer [a]
  exact h a

private theorem both (s t : Set ℕ) :
    ∀ᵂ M, ∀ i : ★ ℕ, test s i → test t i → test (s ∩ t) i := by
  eventually M =>
  intro i a b
  unfold test at *
  transfer [a, b]
  exact ⟨a, b⟩

theorem cast_nat (n : ℕ) : ∀ᵂ M, (n : ★ ℝ) = ☆(n : ℝ) := by
  induction n with
  | zero =>
    eventually M =>
    rw [Nat.cast_zero]
    transfer
    simp
  | succ n ih =>
    eventually M =>
    rw [Nat.cast_succ, ‡ih]
    transfer
    simp

private theorem final_test (n : ℕ) :
    ∀ᵂ M, ∀ i : ★ ℕ, Huge (value id i) → test (Set.Ici n) i := by
  eventually M =>
  intro i h
  have a := (h n).le
  rw [‡(cast_nat n)] at a
  unfold value at a
  unfold test
  transfer +merge [a]
  exact_mod_cast a

/-- Project all the stage tests to an ordinary filter. -/
def indices : Filter ℕ where
  sets := {s | ∀ᶠ q in U, test (M := q.world) s q.i}
  univ_sets := (hU.eventually all_test).mono fun q a => a q.i
  sets_of_superset := fun hs h =>
    ((hU.eventually (stronger h)).and hs).mono fun q hq => hq.1 q.i hq.2
  inter_sets := fun {s t} hs ht =>
    ((hU.eventually (both s t)).and (hs.and ht)).mono fun q hq =>
      hq.1 q.i hq.2.1 hq.2.2

theorem mem {s : Set ℕ} : s ∈ indices hU ↔ ∀ᶠ q in U, test (M := q.world) s q.i := Iff.rfl

theorem free [U.NeBot] : (indices hU).NeBot := by
  rw [neBot_iff, Ne, ← empty_mem_iff_bot, mem]
  intro h
  obtain ⟨q, hn, hy⟩ := ((hU.eventually no_test).and h).exists
  exact hn q.i hy

theorem large_indices : indices hU ≤ atTop := by
  rw [← tendsto_id']
  refine tendsto_atTop.2 fun n => ?_
  exact (mem hU (s := Set.Ici n)).mpr ((hU.eventually (final_test n)).mono fun q h => h q.i q.large)

end

end SectionConjecture.LogBound.Active.Stage
