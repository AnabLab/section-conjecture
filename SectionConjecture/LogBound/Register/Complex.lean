import SectionConjecture.LogBound.Register.Lengths
import SectionConjecture.LogBound.Register.Paired
import SectionConjecture.LogBound.Register.Euclidean

/-!
# Actual lengths on the one-list presentation

Sections 15–16, applied to Lemma 17.1. The internal index j carries
the arithmetic scale u j = (w j)². The single list for the digit tests
has index w j. Its length is the full reading on *both* copies.
The identity log(d²)/log(u j) = log(d)/log(w j) preserves the exact
hot-bound normalization, with no division of the readings by two.
-/

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence.PeriodBounds
open Nonstandard Grid ValuedLattice
open scoped Alphabet
open Filter Topology

namespace SectionConjecture.LogBound.Register

open Active Active.Stage Ranks

noncomputable section

variable {A : ℕ → Type} [∀ j, AddCommGroup (A j)] [∀ j, Alphabet (A j)]
variable {u v : ℕ → ℕ} {c : ℕ}
variable {X Y : Restrictions A}
variable {U : Ultrafilter (Stage u v c)}
variable (hU : Tendsto Stage.world U.toFilter World.good)

/-- Pull back an ordinary subgroup sequence to the labels in use. -/
def along (w : ℕ → ℕ) (X : Restrictions A) : Restrictions (fun j => A (w j)) :=
  fun j => X (w j)

/-- Measure the condition simultaneously on both real copies. -/
def both (w : ℕ → ℕ) (X : Restrictions A) :
    Restrictions (fun j => A (w j) × A (w j)) := paired (along w X)

theorem index_both {w : ℕ → ℕ} {j : ℕ} (hu : u j = w j ^ 2) (h : X ≤ Y) :
    indexCost u (both w X) (both w Y) j =
      Real.log ((X (w j)).relIndex (Y (w j)) : ℝ) / Real.log (w j) := by
  have hd : along w X ≤ along w Y := fun j => h (w j)
  unfold indexCost both
  rw [paired_index hd, hu, Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow,
    mul_div_mul_left _ _ (by norm_num : ((2 : ℕ) : ℝ) ≠ 0)]
  rfl

/-- Common length data of §15. All values are limits on the original
states, including at the sum, intersection and each row kernel. -/
theorem complex {w : ℕ → ℕ}
    (D : Ensemble (fun j => A (w j) × A (w j)) u v c)
    (hu : ∀ᶠ j in indices hU, u j = w j ^ 2)
    {C : ℝ} (hc : ∀ᶠ j in indices hU, cost u (fun i => A (w i) × A (w i)) j ≤ C) :
    ∃ (m : Restrictions A → ℝ) (N : ℝ),
      Length m ∧ Nonempty (Pair m) ∧ Hot ((indices hU).map w) m ∧
      ∀ X, m X ∈ Set.Icc 0 N ∧
        Tendsto (reading D (both w X)) U.toFilter (𝓝 (m X)) := by
  obtain ⟨p, N, hp, hb, hot⟩ := limits hU D hc
  let m := p ∘ both (A := A) w
  have hm : Length m :=
    ⟨fun _ _ h => (paired_length hp).mono (show along w _ ≤ along w _ from fun j => h (w j)),
      fun X Y => (paired_length hp).supermod (along w X) (along w Y)⟩
  have bounded (X) : m X ∈ Set.Icc 0 N := (hb _).1
  refine ⟨m, N, hm, ⟨Euclidean.pair hm bounded⟩, ?_, fun X => hb (both w X)⟩
  intro X Y h r hr
  apply hot (both w X) (both w Y) (paired_mono (fun j => h (w j))) r
  apply (hr.comp (tendsto_map : Tendsto w (indices hU) ((indices hU).map w))).congr'
  exact hu.mono fun j hj => (index_both hj h).symm

end

end SectionConjecture.LogBound.Register
