import SectionConjecture.LogBound.JointPlan.Centres.LiftPairing
import SectionConjecture.LogBound.LocalSplitting.ReceiverPullback

/-!
# Restrictions of the paired lifts at the origin

The inverse fibre map fixes the sheet on the original cover. At a
complex place extending the given embedding, this is exactly the
representative used to start the corresponding marked leg.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound

open OAI.NumberTheory.Transcendence
open LocalSplitting.Receiver.Pullback

variable {k S A E : Type} [Field k] [CommRing S] [CommRing A] [Algebra k A]
    [CommRing E] [Algebra S E] (m : S →+* A) (p : A →ₐ[k] k)
    {z : S →+* k} (h : p.toRingHom.comp m = z)
    {χ : k →+* qbar} {ι : qbar →+* ℂ} {ψ : k →+* ℂ} (agree : ι.comp χ = ψ)

namespace LocalSplitting.Receiver.Pullback

include agree in
/-- The base point is independent of the chosen sheet. -/
theorem embedded_origin_base (a : Sol p.toRingHom (Cover m E)) :
    (ι.comp (origin m p χ a)).comp (algebraMap A (Cover m E)) = ψ.comp p.toRingHom := by
  refine RingHom.ext fun t => ?_
  exact (congrArg (ι.comp χ) (a.commutes t)).trans (RingHom.congr_fun agree (p t))

include agree in
/-- Restricting the inverse image of a lift recovers its original place. -/
theorem embedded_origin_sheet (x : Sol z E) :
    let q := origin m p χ ((fibre m p h).symm x)
    (ι.comp q).comp (fromCover m E) = ψ.comp x.toRingHom := by
  intro q
  have eq := origin_comp m p χ (RingHom.id E) h x
  refine RingHom.ext fun t => ?_
  exact (congrArg ι (RingHom.congr_fun eq t)).trans (RingHom.congr_fun agree (x t))

end LocalSplitting.Receiver.Pullback

namespace JointPlan.Centres.LiftPairing

variable [IsAlgClosed k] [Module.Free S E] [Module.Finite S E] [Algebra.Etale S E]
    (L : LiftPairing (S := S) E k) (i : ℕ) (x : L.Γ i)

include agree

/-- On the arc leg use the paired lift in the fibre over the origin. -/
theorem arc_sheet_origin (ha : L.arc i = z) :
    let q := origin m p χ ((fibre m p h).symm ((L.pair i x).ofEq ha))
    (ι.comp q).comp (fromCover m E) = (L.arcAt i ψ x).toRingHom := by
  intro q
  refine (embedded_origin_sheet m p h agree ((L.pair i x).ofEq ha)).trans ?_
  exact RingHom.ext fun t => (L.arcAt_apply i ψ x t).symm

/-- On the common leg keep the original index. -/
theorem common_sheet_origin (hb : L.common i = z) :
    let q := origin m p χ ((fibre m p h).symm (x.ofEq hb))
    (ι.comp q).comp (fromCover m E) = (L.commonAt i ψ x).toRingHom := by
  intro q
  refine (embedded_origin_sheet m p h agree (x.ofEq hb)).trans ?_
  exact RingHom.ext fun t => (L.commonAt_apply i ψ x t).symm

/-- The common centre supplied by the receiver pairing already comes
with its restriction to the cover, without using an inverse fibre map. -/
theorem common_sheet_of_restriction {R : Type} [CommRing R] (incl : E →+* R)
    (q : R →+* qbar) (hq : q.comp incl = χ.comp x.toRingHom) :
    (ι.comp q).comp incl = (L.commonAt i ψ x).toRingHom := by
  refine RingHom.ext fun t => ?_
  exact (congrArg ι (RingHom.congr_fun hq t)).trans
    ((RingHom.congr_fun agree (x t)).trans (L.commonAt_apply i ψ x t).symm)

end JointPlan.Centres.LiftPairing
end SectionConjecture.LogBound
