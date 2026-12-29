import SectionConjecture.LogBound.PlaneAnchor.ComponentReturn

/-!
# A component basis in the smooth affine locus

For trperiod, Lemma `lem:gen`, C2 of #2721.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source

open AlgebraicGeometry CategoryTheory Module
open OAI.NumberTheory.Transcendence Betti Analytic PeriodBounds MarkedSystems
open Smoothing

/-- Choose the exterior component basis before fixing its rank by
comparison with the smoothing. Avoid both nodes and infinity. -/
theorem exterior_basis {H J : Hall} {s₀ : H.Mark}
    {S : PlaneSpread H.A (H.loc s₀).toRingHom} {d : ℕ} {W : S.Source d}
    (r : W.Restriction J) (x : J.Pt)
    [Cell.HBFinite] [ConnectedSpace (r.I.C.pt (J.seat x))]
    (dim : PureDim (r.I.C.pt (J.seat x)) 1) :
    ∃ n : ℕ, finrank ℚ ((Cell.single r.I.C).HB (J.seat x) ℚ 1) = n ∧
      Nonempty (ComponentBasis (Fin n) (branchEnds r x ∪ atInfinity r x)) := by
  obtain ⟨ends, poles, -⟩ := branch_avoidance r x
  have : ConnectedSpace (r.I.C.pt (Sp.pt x.toRingHom)) :=
    inferInstanceAs (ConnectedSpace (r.I.C.pt (J.seat x)))
  obtain ⟨Y, _, c, hs, n, hn, A, _⟩ :=
    component_fibre r.I.C x.toRingHom dim (ends.union poles)
  obtain ⟨F, -⟩ := carry_component (T := branchEnds r x ∪ atInfinity r x)
    (c.ptHomeo hs) (Equiv.refl (Fin n)) (fun _ h => h) A
  exact ⟨n, hn, ⟨F⟩⟩

end SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source
