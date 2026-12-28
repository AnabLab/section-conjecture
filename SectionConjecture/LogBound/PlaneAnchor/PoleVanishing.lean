import SectionConjecture.LogBound.PlaneAnchor.PointedAxes
import OAI.NumberTheory.Transcendence.Geo.Ideal.Decompose

/-! # Vanishing along the simple poles of an affine chart

On an affine open the stalks identify the principal ideal of the
denominator. Reducedness lets us test membership on complex points.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor

open AlgebraicGeometry AlgebraicGeometry.Scheme.IdealSheafData

/-- A section vanishing on every complex point of a reduced divisor is
divisible by a local equation on any affine open where it is principal. -/
theorem vanishing_of_simple {D : SchFT ℂ} {U : D.X.Opens} (aff : IsAffineOpen U)
    (u : Γ(D.X, U)) (I : D.X.IdealSheafData) [AlgebraicGeometry.IsReduced I.subscheme]
    (hi : ∀ (x : D.X) (hx : x ∈ U), I.stalk x = Ideal.span {D.X.germOs U x hx u})
    (b : Γ(D.X, U)) (hb : ∀ (x : D.ratPt) (hx : x.val.support ∈ U),
      x.val.support ∈ I.support → x.val.evalOs (D.X.germOs U x.val.support hx b) = 0) :
    u ∣ b := by
  have he : I.ideal ⟨U, aff⟩ = Ideal.span {u} := by
    apply ideal_ext aff
    intro x hx
    rw [Ideal.map_span, Set.image_singleton]
    exact (I.map_germOs_ideal ⟨U, aff⟩ x hx).trans (hi x hx)
  rw [← Ideal.mem_span_singleton, ← he, ← vanishingIdeal_support_of_reduced I,
    vanishingIdeal_ideal, PrimeSpectrum.mem_vanishingIdeal]
  intro p hp
  by_contra h
  have hne : ((D.X.basicOpen b : Set D.X) ∩ I.support).Nonempty := by
    refine ⟨aff.fromSpec p, ?_, hp⟩
    change p ∈ aff.fromSpec ⁻¹ᵁ D.X.basicOpen b
    rw [aff.fromSpec_preimage_basicOpen]
    exact h
  obtain ⟨x, hx, hs⟩ := SFT.exists_ratPt_mem (X := D) hne
    ((D.X.basicOpen b).isOpen.isLocallyClosed.inter I.support.isClosed.isLocallyClosed)
  have hU := D.X.basicOpen_le b hx
  have hu : IsUnit (D.X.germOs U x.val.support hU b) :=
    (D.X.mem_basicOpen b _ hU).mp hx
  exact (hu.map x.val.evalOs).ne_zero (hb x hU hs)

end SectionConjecture.LogBound.PlaneAnchor
