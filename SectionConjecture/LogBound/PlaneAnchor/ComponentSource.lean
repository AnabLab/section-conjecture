import SectionConjecture.LogBound.PlaneAnchor.ComponentAvoidance
import SectionConjecture.LogBound.PlaneAnchor.DualLoops
import SectionConjecture.LogBound.PlaneAnchor.SmoothAvoid
import OAI.NumberTheory.Transcendence.Geo.An.Connectivity

/-! # Smooth dual loops on the original component -/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing

open AlgebraicGeometry Module OAI.NumberTheory.Transcendence Analytic

/-- Start solely from a smooth connected projective curve and its finite marked set. -/
theorem component_source [Cell.HBFinite] (C : SchFT ℂ) [Smooth C.π] [IsProjective C.π]
    [ConnectedSpace C.X] (hd : ∀ x, C.π.rdim x = 1)
    {S : Set C.ratPt} (hS : S.Finite) :
    ∃ n : ℕ, finrank ℚ ((Cell.single C).HB (Sp.pt (RingHom.id ℂ)) ℚ 1) = n ∧
      ∃ A : ComponentBasis (Fin n) S, ∀ i, ∃ g : ℝ → C.ratPt,
        SmoothOn g (Set.Icc 0 1) ∧ ∀ t : unitInterval, g t = A.q i t := by
  let : LocallyPathConnectedSpace C.ratPt := CManifold.lpc _
  let : PathConnectedSpace C.ratPt :=
    pathConnectedSpace_iff_connectedSpace.mpr
      ((C.connected_complex_pt_iff (Sp.pt (RingHom.id ℂ))).mpr inferInstance)
  exact component_basis C hd
    (fun x {_} b hb => Integral.dual_loops C _ x b hb) (smooth_avoid C hd) hS

end SectionConjecture.LogBound.PlaneAnchor.Smoothing
