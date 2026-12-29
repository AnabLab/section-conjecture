import SectionConjecture.LogBound.PlaneAnchor.SweptMark
import Mathlib.Topology.Compactness.Compact

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing

open AlgebraicGeometry Filter
open OAI.NumberTheory.Transcendence Betti PeriodBounds MarkedSystems GeometricFamilies
open scoped Topology unitInterval

/-- C2.5, C2.16, trperiod, Lemma `lem:gen`. Sweep the original smooth
fibre along a marked ray. If the projected sweep extends at zero, then
at every short cut its loops read the initial marked row inside any
prescribed tube around the limiting parametrized loop. -/
theorem carried_tube {H : Hall} {n Z : Type} [TopologicalSpace Z]
    (X : SchFT H.A) (m : Marking H n (Cell.single X) 1)
    (a : I → H.Mark) (ha : ContinuousOn a (Set.Ioi 0)) (view : X.X.pt ℂ → Z)
    (g : C(↥(Set.Ioi (0 : I)) × X.pt (H.seat (H.loc (a 1))), X.X.pt ℂ))
    (covers : ∀ t y, X.π.pt (g (t, y)) = H.seat (H.loc (a t.val)))
    (start : ∀ y, g (⟨1, by simp⟩, y) = y.val)
    (f : C(I × X.pt (H.seat (H.loc (a 1))), Z))
    (hf : ∀ (t : ↥(Set.Ioi (0 : I))) y, f (t.val, y) = view (g (t, y)))
    {x : X.pt (H.seat (H.loc (a 1)))} (γ : Path x x)
    (O : Set (I × Z)) (ho : IsOpen O) (hg : ∀ j, (j, f (0, γ j)) ∈ O) :
    ∀ᶠ t in 𝓝[>] (0 : I), ∃ (y : X.pt (H.seat (H.loc (a t)))) (δ : Path y y),
      (∀ j, (j, view (δ j).val) ∈ O) ∧ ∀ k,
        loopValue δ (Cell.singleB _ ℚ 1 X (m.b (a t) k)) =
          loopValue γ (Cell.singleB _ ℚ 1 X (m.b (a 1) k)) := by
  sorry

end SectionConjecture.LogBound.PlaneAnchor.Smoothing
