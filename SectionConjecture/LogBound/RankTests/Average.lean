import SectionConjecture.LogBound.RankTests.Lengths
import SectionConjecture.LogBound.RankTests.Bounds
import SectionConjecture.LogBound.ScalarCopy.Batch

/-!
# Rank estimates on the sampled entries

Lemma 17.1. Compare the two actual marginal readings to charges
averaged over the same list. The comparison value may vary with
the entry and in particular with its active length.
-/

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence.PeriodBounds
open Nonstandard Grid ValuedLattice
open scoped Alphabet
open Filter Topology

namespace SectionConjecture.LogBound.RankTests

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds Groups
open ScalarCopy Register Ranks

open Labels
open Shear (twice)
variable {A B : ℕ → Type} [∀ j, AddCommGroup (A j)] [∀ j, AddCommGroup (B j)]
variable {f : ∀ j, B j →+ A j} {I J D : FI} {p : Labels f I J}

open PadCalculus Availability Active

variable {X : Restrictions A} {Y : Restrictions B}
variable [∀ j, Alphabet (A j)] [∀ j, Alphabet (B j)]
variable [M : World] [Arith M] [BandRules M]
variable {u : ℕ → ℕ} {i : ★ ℕ} {c R : ℕ} {d : Side} {z : ℝ}

/-- A weighted bound with a separate jet calculation for every entry. -/
def Side.average (d : Side) (s : p.Batch u i c) (test : ℕ → ℝ → Prop) (z : ℝ) : Prop :=
  ∃ a : Fin s.n → ℝ, (∀ j, test j.val (a j)) ∧ d.bounds (∑ j, s.weight j * a j) z

/-- Mean of the full-register readings. -/
def ambient (b : Bundle A B u i) (X : Restrictions A) : ℝ :=
  ∑ j, b.weight j * st (amount (b.points j.val).X (paired X))

/-- Mean of the scalar-register readings. -/
def scalars (b : Bundle A B u i) (Y : Restrictions B) : ℝ :=
  ∑ j, b.weight j * st (amount (b.points j.val).Y (paired Y))

namespace Chart

variable [Finite (columns D).E]

/-- The first-list test specified by each matrix on the band. -/
def fullTest (e : Chart p.left D X) (s : p.Batch u i c) (d : Side) (R : ℕ) (j : ℕ) :
    ℝ → Prop :=
  let _ := s.fi
  let _ := s.fj
  let l := s.grids j
  d.Checked R l.P l.m l.β (p.band i) l.v l.Y (e.fullMap i)

/-- The second-list test on the same measurement, restricted to
the sublist before comparing any lengths. -/
def scalarTest (e : Chart p.right D Y) (s : p.Batch u i c) (d : Side) (R : ℕ) (j : ℕ) :
    ℝ → Prop :=
  let _ := s.fi
  let _ := s.fj
  let l := s.grids j
  d.Checked R l.P l.m l.β (p.band i) (l.v ∘ Sum.inr) l.X (e.scalarMap i)

variable {s : p.Batch u i c}

/-- Transfer the finite full-register bound to measured lengths. -/
theorem ambient_bounds (e : Chart p.left D X) (he : (e.param i).Bij)
    (h : (p.first i).comp ((Register.inc (paired X) i).comp (e.param i)) =
      (p.band i).mapZ (e.primary i))
    (b : d.average s (e.fullTest s d R) z) : d.bounds (ambient s.bundle X) z := by
  let _ := s.fi
  let _ := s.fj
  obtain ⟨a, ha, hz⟩ := b
  refine Side.bounds.trans (Side.bounds.mean (a := fun j : Fin s.n =>
    st (amount (s.grids j.val).point.X (paired X))) s.nonneg ?_) hz
  intro j
  rw [e.full_eq (s.grids j.val) he h]
  exact Side.Checked.sound (ha j) (s.grids j.val).generic (s.grids j.val).markers
    (s.grids j.val).costs

/-- Transfer the finite scalar bound using the copied flags and markers. -/
theorem scalar_bounds (e : Chart p.right D Y) (he : (e.param i).Bij)
    (h : (p.second i).comp ((Register.inc (paired Y) i).comp (e.param i)) =
      (p.band i).mapZ (e.scalar i))
    (b : d.average s (e.scalarTest s d R) z) : d.bounds (scalars s.bundle Y) z := by
  let _ := s.fi
  let _ := s.fj
  obtain ⟨a, ha, hz⟩ := b
  refine Side.bounds.trans (Side.bounds.mean (a := fun j : Fin s.n =>
    st (amount (s.grids j.val).point.Y (paired Y))) s.nonneg ?_) hz
  intro j
  rw [e.scalar_eq (s.grids j.val) he h]
  exact Side.Checked.sound (ha j) (s.grids j.val).generic (s.grids j.val).copied.2.1
    (s.grids j.val).copied.2.2.1

end Chart

end
end SectionConjecture.LogBound.RankTests
