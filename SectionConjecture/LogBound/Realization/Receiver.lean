import SectionConjecture.LogBound.Realization.Replication
import SectionConjecture.LogBound.Flags.Receiver

/-!
# Pointwise observations on a replicated family

Theorem 19.1 (`thm:pair5`), §21.7 and §23.8.
Both comparisons are on actual repetitions of the lift law.
Use the same index permutation on all four common references.
The signed estimates remain on the means over the full list.
-/

open Filter Topology

namespace SectionConjecture.LogBound.Realization

noncomputable section

open Flags MeasuredFlags
open scoped Classical

variable {h d i : ℕ} {D : Lifts h d} {σ : ℝ}
variable {ν : Request h d}

/-- A table at one request. The index map for the common list
is taken in its own order, before the final transport. -/
structure Table (D : Lifts h d) (i : ℕ) (ν : Request h d) where
  move : Flags.Transport
  common : D.Repetition i move.arc.n
  arc : D.Repetition i move.arc.n
  data : Test → Window move.arc.n

namespace Table

variable (b : Table D i ν)

/-- The complex list uses one index map for all common tests. -/
def lifts (j : Test) : D.Repetition i b.move.arc.n :=
  if j = .H then b.arc else b.common

/-- Reindex the four common readings together on the finite side. -/
def order (j : Test) : Equiv.Perm (Fin b.move.arc.n) :=
  if j = .H then Equiv.refl _ else b.move.e

/-- Distance from the anchor in the finite-place ordering. -/
def anchor (j : Test) (k : Fin b.move.arc.n) : ℝ :=
  dist (b.move.arc.atlas k).cold (b.move.arc.reference j k)

/-- Individual identifications of the entries. Neither equality
requires comparing a single lift at the finite place to a single
lift at infinity. -/
structure Exact : Prop where
  actual : ∀ j, (b.data j).actual = b.move.actual j
  speed : ∀ j k, (b.anchor j (b.order j k)) ^ 2 =
    D.x i ((b.lifts j).index k) (Reference.probe ν j, .anchor)
  reference : ∀ j k, ((b.data j).geometric k) ^ 2 =
    D.x i ((b.lifts j).index k) (Reference.probe ν j, .distance)

/-- The finite anchor is the full squared mean, before taking any
limit in the scale. -/
theorem Exact.anchor_eq {b : Table D i ν} (e : b.Exact) (j : Test) :
    (b.move.arc.readings j).anchorSq = (D.target i).anchor ν j := by
  have h := (b.lifts j).mean (b.anchor j ∘ b.order j)
    (Reference.probe ν j, .anchor) (e.speed j)
  exact (Equiv.sum_comp (b.order j)
    (fun k => (b.move.arc.n : ℝ)⁻¹ * b.anchor j k ^ 2)).symm.trans h

/-- Recover the full geometric RMS, using the same weights as
the squared anchors. -/
theorem Exact.distance_eq {b : Table D i ν} (e : b.Exact) (j : Test) :
    rms (b.data j).geometric = (D.target i).geometric ν j :=
  congrArg Real.sqrt ((b.lifts j).mean _ _ (e.reference j))

end Table

/-- Each request uses one table for both lists. The two directed
increment estimates can use different approximations and meshes. -/
def observations (b : ∀ ν, Table D i ν) (e : ∀ ν, (b ν).Exact)
    (rows : ∀ ν j, ((b ν).data j).Rows j σ) :
    Observations (D.target i) σ where
  move ν := (b ν).move
  w ν := (b ν).data
  actual ν := (e ν).actual
  anchor ν := (e ν).anchor_eq
  geometric ν := (e ν).distance_eq
  rows := rows

end
end SectionConjecture.LogBound.Realization
