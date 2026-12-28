import OAI.NumberTheory.Transcendence.Geo.Point.Section
import OAI.NumberTheory.Transcendence.Geo.PD.SNC
import OAI.NumberTheory.Transcendence.Geo.Smooth.Morse
import OAI.NumberTheory.Transcendence.Geo.Smooth.Reduced
import OAI.NumberTheory.Transcendence.Geo.Smooth.SNCBasic

/-! # A divisor cut transversely at every geometric point -/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor

open AlgebraicGeometry

/-- The raw equation need only be regular on a neighbourhood of the divisor. -/
theorem reduced_of_tangent {k : Type} [Field k] [IsAlgClosed k]
    {D : SchFT k} [Smooth D.π] (I : D.X.IdealSheafData)
    (U : D.X.Opens) (hu : (I.support : Set D.X) ⊆ (U : Set D.X))
    (z : D.X.Raw) (hz : D.X.RegOn U z)
    (hi : ∀ x ∈ U, I.stalk x = Ideal.span {z x})
    (ht : ∀ x : D.ratPt, x.val.support ∈ I.support →
      ∃ v : D.π.Tangent x.val, v.raw z ≠ 0) :
    AlgebraicGeometry.IsReduced I.subscheme := by
  have hsm (x : D.X) : D.π.SmoothAt x :=
    Scheme.Hom.smooth_iff_forall_smoothAt.mp inferInstance x
  -- At rational points the nonzero derivative makes `z` a one-element coordinate system.
  have hrat (x : D.ratPt) : D.π.SNCAt x.val.support (fun _ : Unit => I) := by
    by_cases hx : x.val.support ∈ I.support
    · obtain ⟨v, hv⟩ := ht x hx
      have hxU : x.val.support ∈ U := hu hx
      refine Scheme.Hom.SNCAt.of_raw (fun _ : Unit => z)
        (((hsm _).coord_unit_iff x.val z).mpr fun hc => hv (hc v))
        (fun _ => hz _ hxU) Subtype.val_injective fun _ => ?_
      filter_upwards [U.isOpen.mem_nhds hxU] with y hy using hi y hy
    · exact Scheme.Hom.SNCAt.of_inactive (fun _ => hx) (hsm _)
  -- The crossing locus is open and contains all rational points, so it is everything.
  have hsnc : D.π.SNC (fun _ : Unit => I) := by
    refine Scheme.Hom.snc_iff.mpr fun x => ?_
    by_contra hx
    obtain ⟨y, hy⟩ := SFT.exists_ratPt_mem ⟨x, hx⟩
      (Scheme.Hom.isOpen_sncAt (f := D.π)
        (D := fun _ : Unit => I)).isClosed_compl.isLocallyClosed
    exact hy (hrat y)
  have : Smooth (D.closedSub I).π := (SFT.snc_closedSub hsnc ()).smooth
  exact Smooth.isReduced (D.closedSub I).π

end SectionConjecture.LogBound.PlaneAnchor
