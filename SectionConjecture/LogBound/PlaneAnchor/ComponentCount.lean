import SectionConjecture.LogBound.PlaneAnchor.CutMarking

/-!
# The component count from two markings

For trperiod, Lemma `lem:gen`, two full markings of the smoothing index
bases of the same fibre, so the component index has as many elements as
the loops enumerated by `Fin n`.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing

open AlgebraicGeometry Module
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies

/-- Read the size of the component index from any full marking on
the smoothing, after choosing the loops with an independent enumeration. -/
theorem component_count {H : Hall} {V : SchFT H.A} {G B : Type}
    [Fintype G] [Fintype B] [DecidableEq G] [DecidableEq B]
    (m : Marking H (G ⊕ B ⊕ G) (Cell.single V) 1)
    {n : ℕ} (w : Marking H (G ⊕ Fin n ⊕ G) (Cell.single V) 1)
    {R : Type} [CommRing R] (C : SchFT R) (s : (Sp R).pt ℂ)
    (hn : finrank ℚ ((Cell.single C).HB s ℚ 1) = n) :
    finrank ℚ ((Cell.single C).HB s ℚ 1) = Fintype.card B := by
  have h := (Module.finrank_eq_card_basis (m.b H.zero)).symm.trans
    (Module.finrank_eq_card_basis (w.b H.zero))
  simp only [Fintype.card_sum, Fintype.card_fin] at h
  omega

end SectionConjecture.LogBound.PlaneAnchor.Smoothing
