import SectionConjecture.LogBound.PlaneAnchor.PointedModel
import OAI.NumberTheory.Transcendence.Geo.Along.An
import OAI.NumberTheory.Transcendence.Geo.Point.ExtGeom
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import OAI.NumberTheory.Transcendence.Geo.PD.Smooth
import OAI.NumberTheory.Transcendence.Geo.An.Eval

/-! # Irreducibility of a pointed model and its complex base change -/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PointedModel

open AlgebraicGeometry OAI.NumberTheory.Transcendence

variable {K : Type} [Field K]

private theorem irreducible_of_connected_fibre (Y : SchFT K) [Smooth Y.π]
    (s : (Sp K).pt ℂ) [ConnectedSpace (Y.pt s)] : IrreducibleSpace Y.X := by
  have hd := Y.denseRange_geom s
  have : PreconnectedSpace Y.X := hd.preconnectedSpace
    (Scheme.pt.continuous_support.comp continuous_subtype_val)
  have : ConnectedSpace Y.X := .mk (hd.nonempty_iff.mp inferInstance)
  have := Y.π.isIntegral_of_smooth
  infer_instance

variable {X : SchFT K} {p q : X.ratPt} {n : ℕ} (M : PointedModel X p q n)
  (σ : K →+* ℂ) [hX : PathConnectedSpace (X.pt (Sp.pt σ))]

include σ hX

/-- A connected complex fibre forces the smooth pointed curve to be irreducible. -/
theorem irreducible : IrreducibleSpace M.C.X := by
  have := (M.fibres σ).1 inferInstance
  exact irreducible_of_connected_fibre M.C (Sp.pt σ)

/-- Irreducibility persists on the complex model for the same embedding. -/
theorem irreducible_baseChange {D : SchFT ℂ} (a : SFT.Cart (Sp.map σ) D M.C) :
    IrreducibleSpace D.X := by
  have := (M.fibres σ).1 inferInstance
  have := a.smooth_π
  let e := a.ptHomeo (s := Sp.pt (.id ℂ)) (t := Sp.pt σ)
    (by rw [Sp.map_pt, Sp.toRingHom_pt, RingHom.id_comp])
  have : ConnectedSpace (D.pt (Sp.pt (.id ℂ))) := e.connectedSpace_iff.mpr inferInstance
  exact irreducible_of_connected_fibre D (Sp.pt (.id ℂ))

end SectionConjecture.LogBound.PlaneAnchor.PointedModel
