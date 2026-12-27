import OAI.NumberTheory.Transcendence.Geo.Betti.ManifoldRank
import SectionConjecture.LogBound.PlaneAnchor.IntegralWaist
import SectionConjecture.LogBound.PlaneAnchor.PinchPieces
import OAI.NumberTheory.Transcendence.Geo.An.Connectivity
import OAI.NumberTheory.Transcendence.Geo.An.Proper
import OAI.NumberTheory.Transcendence.Geo.An.Separated
import OAI.NumberTheory.Transcendence.Geo.An.Smooth

/-! # The top class on a smooth fibre of the smoothing -/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing

open AlgebraicGeometry Module OAI.NumberTheory.Transcendence Betti Analytic

variable [TracePurity] {T : Scheme.{0}} (V : SFT T) (s : T.pt ℂ)

/-- Only this analytic fibre must be smooth. Thus one can also take the
family over an ambient base that contains singular fibres. -/
theorem curve_fibre_at [CompactSpace (V.pt s)] [ConnectedSpace (V.pt s)]
    (dim : PureDim (V.pt s) 1) :
    T2Space (V.pt s) ∧ PathConnectedSpace (V.pt s) ∧ BettiRegular (V.pt s) ∧
      finrank ℚ (cohom ℚ (V.pt s) 2) = 1 ∧ Function.Injective (extendH ℤ ℚ (V.pt s) 2) := by
  have sep : T2Space (V.pt s) := V.π.t2Space_an s
  have := dim.cManifold
  have := CManifold.metrizableSpace_of_lindelof (V.pt s)
  have reg : BettiRegular (V.pt s) := .manifold
  have := reg.slc
  exact ⟨sep, .of_locallyPathConnectedSpace, reg,
    (curveTop reg dim).finrank_eq.trans (Module.finrank_self _), post_top_injective (d := 1) reg dim⟩

/-- The geometric hypotheses on the punctured family give the smooth
fibre inputs to the loop marking and the integral coefficient test. -/
theorem smooth_curve_fibre [UniversallyClosed V.π] [GeometricallyConnected V.π]
    [Smooth V.π] (hd : ∀ x, V.π.rdim x = 1) :
    T2Space (V.pt s) ∧ PathConnectedSpace (V.pt s) ∧ BettiRegular (V.pt s) ∧
      finrank ℚ (cohom ℚ (V.pt s) 2) = 1 ∧ Function.Injective (extendH ℤ ℚ (V.pt s) 2) := by
  have : CompactSpace (V.pt s) := V.π.compactSpace_an s
  have : ConnectedSpace (V.pt s) := V.π.connected_an s
  exact curve_fibre_at V s (fun x => hd _ ▸ V.π.hasDim_an x)

end SectionConjecture.LogBound.PlaneAnchor.Smoothing
