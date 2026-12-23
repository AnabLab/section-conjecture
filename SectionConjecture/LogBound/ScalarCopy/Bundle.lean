import SectionConjecture.LogBound.ScalarCopy.Full

/-!
# A weighted list at one arithmetic stage

Section 14. The number of entries in a list may depend on
the stage. The same weights serve both lists of columns.
-/

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence.PeriodBounds
open Nonstandard Grid ValuedLattice
open scoped Alphabet
open Filter Topology

namespace SectionConjecture.LogBound.ScalarCopy

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds Groups
open DigitWindows Shear Register

variable {A B : ℕ → Type} [∀ j, AddCommGroup (A j)] [∀ j, AddCommGroup (B j)]
variable {f : ∀ j, B j →+ A j} {I J : FI}

variable [∀ j, Alphabet (A j)] [∀ j, Alphabet (B j)]

open PadCalculus Availability Active
variable {u v : ℕ → ℕ} {c : ℕ}

/-- The data of a product ensemble at one stage. -/
structure Bundle [M : World] [Arith M] [BandRules M]
    (A B : ℕ → Type) [∀ j, AddCommGroup (A j)] [∀ j, AddCommGroup (B j)]
    [∀ j, Alphabet (A j)] [∀ j, Alphabet (B j)] (u : ℕ → ℕ) (i : ★ ℕ) where
  points : ℕ → Two A B u i
  n : ℕ
  weight : Fin n → ℝ
  nonneg : ∀ j, 0 ≤ weight j
  total : ∑ j, weight j = 1

/-- Complete a family off a large set without assumptions on the
dimensions or labels there. -/
theorem available (q : Stage u v c) :
    Nonempty (Bundle (M := q.world) A B u q.i) := by
  let : World := q.world
  obtain ⟨e, he⟩ := q.fuel
  obtain ⟨_, hs⟩ := q.grid _ q.scale
  obtain ⟨m, _⟩ := hs Unit (fun _ => e) (fun _ => he)
  exact ⟨fun _ => ⟨engineArena e, rig, (m ()).toRegisterModel, ⊥, ⊥⟩,
    1, fun _ => 1, fun _ => zero_le_one, by simp⟩

/-- Assemble a family over the original stages. -/
def assemble (s : ∀ q : Stage u v c, Bundle (M := q.world) A B u q.i) : Product A B u v c where
  points j q := let : World := q.world; (s q).points j
  n q := let : World := q.world; (s q).n
  weight q := let : World := q.world; (s q).weight
  nonneg q := let : World := q.world; (s q).nonneg
  total q := let : World := q.world; (s q).total

/-- Restrict a product ensemble to one of its stages. -/
def piece (P : Product A B u v c) (q : Stage u v c) :
    Bundle (M := q.world) A B u q.i :=
  let : World := q.world
  ⟨fun j => P.points j q, P.n q, P.weight q, P.nonneg q, P.total q⟩

/-- Realize all the local choices on the same large set. -/
theorem selections {U : Ultrafilter (Stage u v c)}
    (good : ∀ q : Stage u v c, Bundle (M := q.world) A B u q.i → Prop)
    (h : ∀ᶠ q in U.toFilter, ∃ s, good q s) :
    ∃ P : Product A B u v c, ∀ᶠ q in U.toFilter, good q (piece P q) := by
  classical
  let s (q : Stage u v c) := if e : ∃ b, good q b then e.choose
    else (available (A := A) (B := B) q).some
  refine ⟨assemble s, ?_⟩
  filter_upwards [h] with q e
  let : World := q.world
  change good q (s q)
  dsimp only [s]
  split
  · exact e.choose_spec
  · contradiction

end
end SectionConjecture.LogBound.ScalarCopy
