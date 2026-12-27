import SectionConjecture.LogBound.CorrectionSlots.Changes

/-!
# No point coordinate in an active correction

Pocode 148–193 and Proof-ScalarJunction. Even after collecting,
relabelling and duplicating both lists, the displacement of a
moving point is immaterial to a shutter monomial.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.MarkedWindows.PhysicalTape

noncomputable section

open OAI.NumberTheory.Transcendence Groups PadicSchanuel Encoding EncodingParameters Polylogarithm
open RegisterMatch MvPolynomial Coding Coding.OutputJets PhysicalRatios Scales
open scoped Classical

variable {V : FI} {z : Parameters} {I : Type} (T : PhysicalTape V z I)

/-- The slot of one moving point coordinate. -/
def pointIndex (i : V.α) : z.model.Q := T.coord (.inl (.inl i))

theorem point_exponent {u : IntegerEncodingPolynomial (arity V)} {a : z.model.Q →₀ ℕ}
    (ha : a ∈ (T.weight (collapse (pointLetters V) u)).support) (i : V.α) :
    a (T.pointIndex i) = 0 := by
  obtain ⟨m, hm, rfl, _⟩ := T.origin (u := collapse (pointLetters V) u) ha
  obtain ⟨s, _, rfl⟩ := collapse_support hm
  rw [pointIndex, Finsupp.mapDomain_apply_of_injective T.coord.injective, restrict_apply,
    drop_apply, ite_eq_left (point_mem i)]

variable [Fintype I] [DecidableEq I]

theorem omit_points (s : Bool)
    (a : (z.layout I).shape.active (T.corrected.step s) T.i) (i : V.α) :
    a.val (T.pointIndex i) = 0 := by
  rcases (T.corrected.moving s a.val).mp a.property with ⟨j, hj⟩ | ⟨_, j, hj⟩
  · exact T.point_exponent (u := T.first j) hj i
  · exact T.point_exponent (u := T.second j) hj i

theorem correction_degree {B : Band} {k : ℝ} {r r₁ r₂ : output V → ℝ}
    (h : T.Bounds B k r r₁ r₂) (s : Bool)
    (a : (z.layout I).shape.active (T.corrected.step s) T.i) :
    0 < a.val T.rampIndex ∧ a.val T.rampIndex ≤ ⌈k ^ (4 * B.upper)⌉₊ ∧
      ∀ j, (a.val j : ℝ) ≤ a.val T.rampIndex * T.rates (combined r r₁ r₂ s) j := by
  have ha := a.property
  rw [Shape.mem_active] at ha
  exact h.corrected.step s ha.1

end
end SectionConjecture.LogBound.MarkedWindows.PhysicalTape
