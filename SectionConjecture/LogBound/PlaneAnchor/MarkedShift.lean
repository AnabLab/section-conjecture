import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Marking.Functoriality
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.CompatibleMaps

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneTest

open AlgebraicGeometry
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies

/-- A matrix comparing the two markings of a family of identical fibres
at a single point compares the markings throughout a path-connected base. -/
theorem marked_shift [BettiMarkingLaws] {H : Hall} {n : Type} [Fintype n] [DecidableEq n]
    {X : Cell (SchFT H.A)} (hX : Compatible X) {d : ℤ} (m : Marking H n X d)
    {T : Type*} [TopologicalSpace T] [PathConnectedSpace T] (s t : C(T, H.Mark))
    (e : ∀ x, H.loc (s x) = H.loc (t x)) (M : Matrix n n ℚ) (x₀ : T)
    (h : ∀ i, Marking.remark (e x₀) (m.b (s x₀) i) = ∑ j, M j i • m.b (t x₀) j) :
    ∀ x i, Marking.remark (e x) (m.b (s x) i) = ∑ j, M j i • m.b (t x) j := by
  obtain ⟨R, hR, -⟩ := BettiMarkingLaws.rod 2 (BettiMarkingLaws.solid hX) m
  have hM : (R.shift (s x₀) (t x₀) (e x₀)).val = M := by
    ext j i
    have hi := congrArg (fun v => (m.b (t x₀)).repr v j)
      ((hR.shift (s x₀) (t x₀) (e x₀) i).symm.trans (h i))
    simpa only [Module.Basis.repr_sum_self] using hi
  intro x i
  rw [hR.shift (s x) (t x) (e x) i, R.shift_eq s t e x x₀, hM]

end SectionConjecture.LogBound.PlaneTest
