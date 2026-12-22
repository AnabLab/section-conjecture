import SectionConjecture.LogBound.Flags.Increments
import SectionConjecture.LogBound.Flags.Selection

/-!
# Identification on a receiver

§21.7, Lemmas 21.4–21.5 and the fifth step in the addendum's
expansion of Theorem 19.1. The common point is first carried along
the shared change of marking. The last two Taylor transports act on
the arc. The latter only need the distance identity (21.5) for four
references. H is measured directly on the full arc point.
-/

open Filter

namespace SectionConjecture.LogBound.Flags

open Test

noncomputable section

/-- The shared change of markings and the two final transports at p.
The permutation of the complete index sets is the same for the four
common references. The common V at the request is already twisted. -/
structure Transport where
  arc : Sample
  e : Equiv.Perm (Fin arc.n)
  Y : Type
  [metric : PseudoMetricSpace Y]
  point : Fin arc.n → Y
  ref : Test → Fin arc.n → Y
  shared : Fin arc.n → Y → arc.X
  iso : ∀ i, Isometry (shared i)
  carries : ∀ j, j ≠ H → ∀ i, shared i (ref j i) = arc.reference j (e i)
  D : Fin arc.n → arc.X → arc.X
  strip : ∀ j, j ≠ H → ∀ i x,
    dist (D i x) (arc.reference j (e i)) = dist x (arc.reference j (e i))
  compose : ∀ i, D i (shared i (point i)) = arc.z (e i)

attribute [instance] Transport.metric

namespace Transport

variable (s : Transport)

/-- The actual distances before the two identifications. -/
def actual (j : Test) (i : Fin s.arc.n) : ℝ :=
  if j = H then s.arc.distances H i else dist (s.point i) (s.ref j i)

/-- §21.7 (`sec:fivechecks`). Identify the four common readings
index by index with the readings of the one point used at H. -/
theorem common (j : Test) (hj : j ≠ H) :
    s.actual j = s.arc.distances j ∘ s.e := by
  funext i
  rw [actual, ite_eq_right hj, Function.comp_apply, Sample.distances, ← s.compose,
    s.strip j hj, ← s.carries j hj, (s.iso i).dist_eq]

end Transport

/-- Data after successful unit choices at one replica. Each requested
reading uses the same geometric targets as the complex calculation
and the actual distances of the same transport. -/
structure Observations {h d : ℕ} (a : Targets h d) (σ : ℝ) where
  move : Request h d → Transport
  w : ∀ ν, Test → Window (move ν).arc.n
  actual : ∀ ν j, (w ν j).actual = (move ν).actual j
  anchor : ∀ ν j, ((move ν).arc.readings j).anchorSq = a.anchor ν j
  geometric : ∀ ν j, rms (w ν j).geometric = a.geometric ν j
  rows : ∀ ν j, (w ν j).Rows j σ

variable {h d : ℕ} {a : Targets h d} {σ : ℝ}
  {U : Ultrafilter ℕ} {ok : ℕ → ℕ → Prop}

/-- Use the original indexes at H and the *one* permutation at
all four common references. -/
def Observations.matched (o : Observations a σ) (ν : Request h d) : Matched where
  sample := (o.move ν).arc
  w := o.w ν
  reindex := (o.move ν).e
  arc := by rw [o.actual]; funext i; simp [Transport.actual]
  common j hj := (o.actual ν j).trans ((o.move ν).common j hj)

/-- Before fixing the private phase and choosing units. The row
witnesses must apply to every single admissible choice shared by
all the tests on each receiver, on the successful cloud indices. -/
structure ReplicaTests (a : Targets h d) (σ : ℝ) (U : Ultrafilter ℕ) (ok : ℕ → ℕ → Prop) where
  errors : Errors
  units : Units h d U ok
  readings : ∀ i, (∀ r, errors.cost r i < 1) →
    ∀ u : ∀ b ν, units.tuples b ν,
      (∀ᶠ b in U, ok b i ∧ ∀ ν, units.valid i b ν (u b ν)) →
      Nonempty (Observations a σ)

/-- The arithmetic comparison for a single replica follows by
integrating the scored rows and applying the two transports. -/
def ReplicaTests.replica (p : ReplicaTests a σ U ok) : Replica a σ U ok where
  errors := p.errors
  units := p.units
  compare i hi u hu := by
    obtain ⟨o⟩ := p.readings i hi u hu
    exact ⟨o.matched, o.anchor, o.geometric, fun ν j => (o.rows ν j).estimates⟩

end
end SectionConjecture.LogBound.Flags
