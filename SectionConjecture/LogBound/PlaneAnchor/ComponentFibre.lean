import SectionConjecture.LogBound.PlaneAnchor.ComponentSource
import OAI.NumberTheory.Transcendence.Geo.Along.An
import OAI.NumberTheory.Transcendence.Geo.Betti.PullH
import OAI.NumberTheory.Transcendence.Geo.Smooth.Criterion
import OAI.NumberTheory.Transcendence.Geo.Smooth.Rdim

/-!
# Smooth component loops at a geometric point of the pencil

The algebraic fibre over ℂ provides the curves of integration. Keep its
Cartesian presentation to use these very paths in the return formulas
and compute the rank in the original incidence diagram.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing

open AlgebraicGeometry CategoryTheory Module OAI.NumberTheory.Transcendence Betti Analytic

local notation "sℂ" => Sp.pt (RingHom.id ℂ)

/-- Specialize a projective component, carrying both the prescribed finite
exceptional set and the parameter of each smooth loop. -/
theorem component_fibre [Cell.HBFinite] {R : Type} [CommRing R] (C : SchFT R)
    [Smooth C.π] [IsProjective C.π] (x : R →+* ℂ)
    [ConnectedSpace (C.pt (Sp.pt x))] (dim : PureDim (C.pt (Sp.pt x)) 1)
    {S : Set (C.pt (Sp.pt x))} (fin : S.Finite) :
    ∃ (Y : SchFT ℂ) (_ : Smooth Y.π) (c : SFT.Cart (Sp.map x) Y C)
      (hs : (Sp.map x).pt sℂ = Sp.pt x) (n : ℕ),
      finrank ℚ ((Cell.single C).HB (Sp.pt x) ℚ 1) = n ∧
      ∃ A : ComponentBasis (Fin n) ((c.ptEquiv' hs) ⁻¹' S),
      ∀ i, ∃ g : ℝ → Y.ratPt, SmoothOn g (Set.Icc 0 1) ∧
        ∀ t : unitInterval, g t = A.q i t := by
  let Y := C.baseChange (Sp.map x)
  let c := C.cart (Sp.map x)
  have hs : (Sp.map x).pt sℂ = Sp.pt x := by
    rw [Sp.map_pt, Sp.toRingHom_pt, RingHom.id_comp]
  let e : Y.ratPt ≃ₜ C.pt (Sp.pt x) := c.ptHomeo hs
  have sm : Smooth Y.π := MorphismProperty.of_isPullback (P := @Smooth) c.pb inferInstance
  have : IsProjective Y.π := IsProjective.of_isPullback c.pb inferInstance
  have : ConnectedSpace Y.ratPt := e.symm.surjective.connectedSpace e.symm.continuous
  have : ConnectedSpace Y.X := (Y.connected_complex_pt_iff sℂ).mp inferInstance
  let y : Y.ratPt := Classical.ofNonempty
  have hd (a : Y.X) : Y.π.rdim a = 1 := by
    rw [Y.π.isLocallyConstant_rdim.apply_eq_of_preconnectedSpace a y.val.support,
      Scheme.Hom.rdim_baseChange c.pb]
    have eq : (e y).val.support = c.hom y.val.support := Scheme.pt.support_pt _ _
    rw [← eq]
    exact (C.π.cdim_an (e y)).symm.trans (dim (e y)).cdim_eq
  obtain ⟨n, size, A, smooth⟩ := component_source Y hd (fin.preimage e.injective.injOn)
  refine ⟨Y, sm, c, hs, n, ?_, A, smooth⟩
  rw [(Cell.singleB _ ℚ 1 Y).finrank_eq] at size
  rw [(Cell.singleB _ ℚ 1 C).finrank_eq]
  let g : C(Y.ratPt, C.pt (Sp.pt x)) := ⟨e, e.continuous⟩
  exact (LinearEquiv.ofBijective (pullH ℚ g 1)
    (pullH_bijective ℚ g e.isHomeomorph 1)).finrank_eq.trans size

end SectionConjecture.LogBound.PlaneAnchor.Smoothing
