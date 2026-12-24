import SectionConjecture.LogBound.TorusCovariance.Chain
import SectionConjecture.LogBound.OrderedBounds.Path

/-!
# Representing a passive frequency register

Section 21 (`eq:realproduct5`). Use the identity transition on a
stationary axis to write a repeated action on a genuine product
register. This only describes the shape of a matrix. It does not
add an arithmetic step or assume that its argument splits.
-/

namespace SectionConjecture.LogBound.FrequencySlots

noncomputable section
open OAI.NumberTheory.Transcendence PadicSchanuel
open Matrix Polylogarithm TorusActions TorusCovariance FourierFrames
open scoped Classical Kronecker
attribute [local instance] TorusCovariance.Run.fin TorusCovariance.Run.dec

variable {S : Shape} {y : S.Q → ℂˣ}
variable {N : ℕ} [NeZero N] {L : Type} [Fintype L] [DecidableEq L]
    (p : GL S.Wire (ZMod N) →* Equiv.Perm L)
    (v : AbsoluteValue ℂ ℝ) (c : S.Code) (i : S.Q) (D : ℕ)

/-- Stay at the marked point, retaining all root choices. -/
def still (a : Endpoint N y) : Route N i y y :=
  ⟨a, a, rfl, fun _ _ => rfl⟩

/-- This is literally the identity matrix, for any width. -/
theorem trivial_port (a : Endpoint N y) :
    (still i a).port p v c D a a = 1 := by
  rw [Route.port, Route.basic, Vertex.leg]
  simp only [still, extra, same, map_one, one_mul, inv_one, mul_one]
  exact rootTransport_self D p (IsPrimitiveRoot.coe_units_iff.mpr a.primitive) _

variable {v} {o x : Vertex S N}

/-- Add the retained frequency register to the ordered list. -/
def extend (q : Ordered v o x) (h : Small v c i x.y) : Ordered v o x :=
  .add q i c D (still i x.first) (still i x.second) h h

/-- The common calculation acts blockwise at all frequencies. -/
theorem common (q : Ordered v o x) (h : Small v c i x.y) :
    ((extend c i D q h).products p).common = keep D (q.products p).common := by
  change (still i x.first).port (q.products p).act v c D x.first x.first *
    keep D (q.products p).common = _
  rw [trivial_port, one_mul]

/-- The calculation on the arc has exactly the same block structure. -/
theorem arc (q : Ordered v o x) (h : Small v c i x.y) :
    ((extend c i D q h).products p).arc = keep D (q.products p).arc := by
  change (still i x.second).port (q.products p).act v c D x.second x.second *
    keep D (q.products p).arc = _
  rw [trivial_port, one_mul]

section

open LocalWeights UltrametricAbsoluteValue OrderedBounds

variable [UltrametricAbsoluteValue ℂ]

omit [NeZero N] in
/-- A stationary unit makes no contribution even to the
endpoint cost used as a sufficient estimate for the true gates. -/
theorem cost_eq (q : Ordered ν o x) (h : Small ν c i x.y)
    (hu : ν (x.y i).val = 1) :
    total (extend c i D q h) = total q := by
  simp [extend, total, cost, size, hu]

end

end
end SectionConjecture.LogBound.FrequencySlots
