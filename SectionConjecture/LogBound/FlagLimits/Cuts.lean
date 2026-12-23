import SectionConjecture.LogBound.FlagLimits.Measured
import SectionConjecture.LogBound.Register.Exact

/-!
# Internal charts for external flags

Sections 14–16. The positive levels are indexed from zero here.
A separate event is used for each fixed finite flag of ordinary
subgroup sequences. The embeddings and state stay unchanged.
-/

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence.PeriodBounds
open Nonstandard Grid ValuedLattice
open scoped Alphabet
open Filter Topology

namespace SectionConjecture.LogBound.FlagLimits

noncomputable section

open FlagMetric Ranks Active Active.Stage

variable {A : ℕ → Type} [∀ k, AddCommGroup (A k)] [∀ k, Alphabet (A k)]

/-- All positive terms after the first. Projecting through the
first inclusion computes exactly the lengths in the original group. -/
theorem after (Y : ℕ → Restrictions A) (down : Antitone Y) (n : ℕ) :
    ∀ᵂ M, ∀ [DistanceKit M] (i : ★ ℕ),
      ∃ f : Chain (Register.sub (Y 0) i), f.count = n ∧
        ∀ {ρ : ★ ℝ} {a : ★ Arena} {t : Temp} {b : RegisterModel ρ a t}
          (X : b.Obj (Register.wire A i)) (j : ℕ), j < n →
          f.term (pull (Register.inc (Y 0) i) X) j = Register.amount X (Y (j+1)) := by
  induction n generalizing Y with
  | zero =>
    eventually M =>
    intro _ i
    refine ⟨.stop _, rfl, ?_⟩
    intro _ _ _ _ X j hj
    exact (Nat.not_lt_zero j hj).elim
  | succ n ih =>
    have r := ih (fun j => Y (j+1)) (fun _ _ h => down (Nat.succ_le_succ h))
    have f := Register.factor (down (show 0 ≤ 1 by decide))
    eventually M =>
    intro _ i
    have he := ‡f i
    have hi := ‡(Register.injection (Y 1)) i
    let j := Register.incl (down (show 0 ≤ 1 by decide)) i
    have hj : j.Inj := by
      intro x y eq
      apply hi
      rw [← he, Hom.comp_apply, Hom.comp_apply, eq]
    obtain ⟨e, h⟩ := ChartKit.honest hj.ses
    obtain ⟨g, hc, hg⟩ := ‡r i
    refine ⟨.step j j.cout hj.ses e h g, congrArg Nat.succ hc, ?_⟩
    intro ρ a t b X k hk
    cases k with
    | zero =>
      rw [Chain.term, ← pull_comp, he]
      rfl
    | succ k =>
      rw [Chain.term, ← pull_comp, he]
      exact hg X k (Nat.lt_of_succ_lt_succ hk)

/-- Any fixed number of successive restrictions can be read by
one internal chain. Its cuts work for every register model and
every point of the family. -/
theorem cuts (Y : ℕ → Restrictions A) (down : Antitone Y) (n : ℕ) :
    ∀ᵂ M, ∀ [DistanceKit M] (i : ★ ℕ),
      ∃ f : Chain (Register.wire A i), f.count = n+1 ∧
        ∀ {ρ : ★ ℝ} {a : ★ Arena} {t : Temp} {b : RegisterModel ρ a t}
          (X : b.Obj (Register.wire A i)) (j : ℕ), j < n+1 →
          f.term X j = Register.amount X (Y j) := by
  eventually M =>
  intro _ i
  obtain ⟨g, hc, hg⟩ := ‡(after Y down n) i
  have hi := ‡(Register.injection (Y 0)) i
  obtain ⟨e, h⟩ := ChartKit.honest hi.ses
  refine ⟨.step _ _ hi.ses e h g, congrArg Nat.succ hc, ?_⟩
  intro ρ a t b X j hj
  cases j with
  | zero => rfl
  | succ j => exact hg X j (Nat.lt_of_succ_lt_succ hj)

end
end SectionConjecture.LogBound.FlagLimits
