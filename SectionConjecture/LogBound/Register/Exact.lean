import SectionConjecture.LogBound.Active.Limits
import SectionConjecture.LogBound.Ranks.Pair

/-!
# Internal wires of sequences of subgroups

Section 15 (`sec:metric`). Use the chosen stage index for the whole
group and all its restrictions. Inclusion and exactness are eventual
in the models, separately for each fixed pair of standard sequences.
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

section
variable [M : World]

@[implicit_reducible] def wire (A : ℕ → Type) [∀ j, AddCommGroup (A j)] [∀ j, Alphabet (A j)]
    (i : ★ ℕ) : Wire := ☆(DigitWindows.PairedData.ofW (A i))

@[implicit_reducible] def sub (X : Restrictions A) (i : ★ ℕ) : Wire :=
  ☆(DigitWindows.PairedData.ofW (X i))

@[implicit_reducible] def inc (X : Restrictions A) (i : ★ ℕ) : Hom (sub X i) (wire A i) :=
  ☆((X i).subtype)

@[implicit_reducible] def incl (h : X ≤ Y) (i : ★ ℕ) : Hom (sub X i) (sub Y i) :=
  ☆(AddSubgroup.inclusion (h i))

end

theorem injection (X : Restrictions A) : ∀ᵂ M, ∀ i : ★ ℕ, (inc X i).Inj := by
  eventually M =>
  intro i x y eq
  unfold inc sub wire at *
  transfer +merge [eq]
  exact Subtype.ext eq

theorem factor (h : X ≤ Y) : ∀ᵂ M, ∀ i : ★ ℕ, (inc Y i).comp (incl h i) = inc X i := by
  eventually M =>
  intro i
  unfold incl inc sub wire
  transfer +merge
  rfl

section
variable [M : World]

/-- Difference inclusion of the intersection in the product. -/
@[implicit_reducible] def diff (X Y : Restrictions A) (i : ★ ℕ) :
    Hom (sub (X ⊓ Y) i) ((sub X i).prod (sub Y i)) :=
  (incl inf_le_left i).prod (-(incl inf_le_right i))

/-- Sum map to the join. -/
@[implicit_reducible] def add (X Y : Restrictions A) (i : ★ ℕ) :
    Hom ((sub X i).prod (sub Y i)) (sub (X ⊔ Y) i) :=
  (incl le_sup_left i).coprod (incl le_sup_right i)

end

theorem sequence (X Y : Restrictions A) : ∀ᵂ M, ∀ i : ★ ℕ, (diff X Y i).SES (add X Y i) := by
  eventually M =>
  intro i
  refine ⟨?_, ?_, ?_⟩
  · intro x y e
    unfold diff incl sub at *
    transfer +merge [e]
    exact Subtype.ext (congrArg (fun z => z.1.val) e)
  · intro z
    unfold diff add incl sub at *
    transfer +merge
    rcases z with ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    constructor
    · intro e
      have eq : x + y = 0 := congrArg Subtype.val e
      have he := eq_neg_of_add_eq_zero_left eq
      subst x
      exact ⟨⟨-y, hx, (Y i).neg_mem hy⟩, Prod.ext rfl (Subtype.ext (neg_neg y))⟩
    · rintro ⟨⟨w, hw⟩, e⟩
      have e₁ : w = x := congrArg (fun z => z.1.val) e
      have e₂ : -w = y := congrArg (fun z => z.2.val) e
      exact Subtype.ext (show x + y = 0 by rw [← e₁, ← e₂, add_neg_cancel])
  · intro z
    unfold add incl sub at *
    transfer +merge
    obtain ⟨z, hz⟩ := z
    obtain ⟨x, hx, y, hy, rfl⟩ := AddSubgroup.mem_sup.mp hz
    exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), rfl⟩

/-- Length of the restriction before taking the standard part. -/
def amount [M : World] [Arith M] [ExactWireKit M] {ρ : ★ ℝ} {b : ValuedLattice ρ}
    {i : ★ ℕ} (x : b.Obj (wire A i)) (X : Restrictions A) : ★ ℝ :=
  size (pull (inc X i) x)

/-- An inclusion of subgroups preserves the direction of the length inequality. -/
theorem mono (h : X ≤ Y) :
    ∀ᵂ M, ∀ [ExactWireKit M] {ρ : ★ ℝ} {b : ValuedLattice ρ}
      {i : ★ ℕ} (x : b.Obj (wire A i)), amount x X ≤ amount x Y := by
  eventually M =>
  intro _ _ _ i x
  have f := ‡(factor h) i
  have hj := ‡(injection X) i
  have j : (incl h i).Inj := by
    intro a b eq
    apply hj
    rw [← f, Hom.comp_apply, Hom.comp_apply, eq]
  unfold amount
  rw [← f, pull_comp, ← size_push_inj j]
  exact size_mono (push_pull_le ..)

/-- Use the exact sequence for the product, grading it with respect to
its difference subgroup. Only the pushforward to the sum loses size. -/
theorem supermod (X Y : Restrictions A) :
    ∀ᵂ M, ∀ [ExactWireKit M] {ρ : ★ ℝ} {b : ValuedLattice ρ}
      {i : ★ ℕ} (x : b.Obj (wire A i)),
      amount x X + amount x Y ≤ amount x (X ⊓ Y) + amount x (X ⊔ Y) := by
  eventually M =>
  intro _ _ _ i x
  have ses := ‡(sequence X Y) i
  have a := ‡(factor (show X ⊓ Y ≤ X from inf_le_left)) i
  have b := ‡(factor (show X ≤ X ⊔ Y from le_sup_left)) i
  have d := ‡(factor (show Y ≤ X ⊔ Y from le_sup_right)) i
  unfold amount
  rw [← size_prod, ← size_grade ses, diff, add, pull_pair, push_coprod]
  apply add_le_add
  · exact size_mono (inf_le_left.trans (by rw [← pull_comp, a]))
  · apply size_mono
    apply sup_le
    · rw [push_le, ← le_pull, ← pull_comp, b]
    · rw [push_le, ← le_pull, ← pull_comp, d]

/-- The finite-model form of the hot bound at the end of §15. -/
theorem increase (h : X ≤ Y) :
    ∀ᵂ M, ∀ [ExactWireKit M] {ρ : ★ ℝ} {b : ValuedLattice ρ}
      {i : ★ ℕ} (x : b.Obj (wire A i)), amount x Y ≤
        amount x X + ((sub Y i).mass ρ - (sub X i).mass ρ) := by
  eventually M =>
  intro _ _ _ i x
  have f := ‡(factor h) i
  have t := gap_pull (incl h i) ⊤ (pull (inc Y i) x)
  rw [pull_top, ← pull_comp, f, gap_top, gap_top] at t
  unfold amount
  linarith only [t]

end

end SectionConjecture.LogBound.Register
