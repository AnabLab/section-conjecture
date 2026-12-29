import OAI.AlgebraicGeometry.ZilberPink.Tangent.Diagram
import OAI.AlgebraicGeometry.FormalGeometry.Completion.NoetherianComponents
import OAI.NumberTheory.Transcendence.Geo.Smooth.Affine
import Mathlib.RingTheory.Spectrum.Prime.Noetherian
import Mathlib.RingTheory.RingHom.Etale

/-!
# Strict tangential edges from pointed étale charts

This file proves C2.16 of the plan on issue #2721: a pointed étale chart restricts to
its connected component and gives a strict square of tangential edges.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Transport

open AlgebraicGeometry
open OAI.AlgebraicGeometry.ZilberPink Tangent
open OAI.AlgebraicGeometry.FormalGeometry.Completion.NoetherianComponents.Construction

/-- Restrict a pointed étale chart to its scheme connected component
and form a strict edge over the given edge. The new face map records
the chosen complex point itself. -/
theorem pointed_edge {R W B : Type} [CommRing R] [CommRing W] [CommRing B]
    [IsNoetherianRing B] (F : Edge R W)
    (f : F.A →+* B) [Etale (Sp.map f)]
    (x : R →+* ℂ) (u : B →+* ℂ) (hu : u.comp f = x.comp F.base) :
    ∃ (V : Type) (_ : CommRing V) (E : Edge ℂ V) (i : B →+* E.A) (g : E.Square F),
      IsOpenImmersion (Sp.map i) ∧
      Set.range (PrimeSpectrum.comap i) = connectedComponent
        (⟨RingHom.ker u, RingHom.ker_isPrime u⟩ : PrimeSpectrum B) ∧
      E.base.comp i = u ∧ g.ambient = i.comp f ∧ g.face = x ∧
      g.e = 1 ∧ Etale (Sp.map g.ambient) := by
  classical
  let p : PrimeSpectrum B := ⟨RingHom.ker u, RingHom.ker_isPrime u⟩
  have hc := noetherian_connectedComponent_isClopen (PrimeSpectrum B) p
  obtain ⟨e, _, he⟩ := PrimeSpectrum.exists_idempotent_basicOpen_eq_of_isClopen hc
  let A := Localization.Away e
  let i : B →+* A := algebraMap B A
  have hi : IsOpenImmersion (Sp.map i) := IsOpenImmersion.of_isLocalization e
  have hrange : Set.range (PrimeSpectrum.comap i) = connectedComponent p :=
    (PrimeSpectrum.localization_away_comap_range A e).trans he.symm
  have hue : IsUnit (u e) := by
    apply isUnit_iff_ne_zero.mpr
    have hp : p ∈ (PrimeSpectrum.basicOpen e : Set (PrimeSpectrum B)) := by
      rw [← he]
      exact mem_connectedComponent
    exact hp
  let v : A →+* ℂ := IsLocalization.Away.lift e hue
  have hv : v.comp i = u := IsLocalization.Away.lift_comp e hue
  have : PreconnectedSpace (PrimeSpectrum A) := by
    constructor
    have hemb := PrimeSpectrum.localization_away_isOpenEmbedding A e
    apply hemb.isEmbedding.isInducing.isPreconnected_image.mp
    rw [Set.image_univ]
    change IsPreconnected (Set.range (PrimeSpectrum.comap i))
    rw [hrange]
    exact (isConnected_connectedComponent (x := p)).isPreconnected
  have : ConnectedSpace (PrimeSpectrum A) :=
    ⟨⟨⟨RingHom.ker v, RingHom.ker_isPrime v⟩⟩⟩
  let h := i.comp f
  have hh : Etale (Sp.map h) := by
    dsimp only [h]
    rw [Sp.map_comp]
    infer_instance
  let : Algebra ℚ A := (h.comp (algebraMap ℚ F.A)).toAlgebra
  have hs : Clear (h F.t) := by
    have hs' : h.Smooth :=
      ((RingHom.etale_iff_formallyUnramified_and_smooth h).mp
        ((Sp.etale_map_iff h).mp hh)).2
    have heq : axis (h F.t) = h.comp (axis F.t) :=
      axis_ext (by simp only [RingHom.comp_apply, axis_X])
    rw [Clear, heq]
    exact F.smooth.comp hs'
  let V := Localization.Away (h F.t)
  let E : Edge ℂ V :=
    { A := A
      t := h F.t
      base := v
      loc := algebraMap A V
      smooth := hs
      zero := by
        change v (i (f F.t)) = 0
        calc
          v (i (f F.t)) = u (f F.t) := RingHom.congr_fun hv (f F.t)
          _ = x (F.base F.t) := RingHom.congr_fun hu F.t
          _ = 0 := by rw [F.zero, map_zero]
      away := by rw [toAlgebra_algebraMap]; infer_instance
      conn := hs.conn }
  let g : E.Square F := E.square h x 1 (by simp [E]) (by
    change x.comp F.base = v.comp (i.comp f)
    rw [← RingHom.comp_assoc, hv, hu])
  exact ⟨V, inferInstance, E, i, g, hi, hrange, hv, rfl, rfl, rfl, hh⟩

end SectionConjecture.LogBound.PlaneAnchor.Transport
