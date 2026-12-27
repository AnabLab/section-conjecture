import SectionConjecture.LogBound.LocalSplitting.ReceiverPullback

/-!
# A common pair origin for a row of lifts

Trmark 119–145. Pull every lift of the translated point back to the
same point of the pair chart, preserving its restriction to the cover.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LocalSplitting.Receiver.Pullback

open OAI.NumberTheory.Transcendence

/-- A family over the image of a pair point lifts to a family over
that pair point, with each original cover reading unchanged. -/
theorem exists_pair_origins {A D ι : Type} [CommRing A] [CommRing D]
    (m : D →+* A) (E : Type) [CommRing E] [Algebra D E]
    (p : A →+* qbar) (x : ι → E →+* qbar)
    (hx : ∀ i, (x i).comp (algebraMap D E) = p.comp m) :
    ∃ y : ι → Cover m E →+* qbar, (∀ i, (y i).comp (fromCover m E) = x i) ∧
      ∀ i, (y i).comp (algebraMap A (Cover m E)) = p := by
  let := m.toAlgebra
  let e : Sol p (Cover m E) ≃ Sol (p.comp m) E := Sol.tensorEquiv
  let a (i : ι) : Sol (p.comp m) E := ⟨x i, RingHom.congr_fun (hx i)⟩
  refine ⟨fun i => (e.symm (a i)).toRingHom, fun i => ?_, fun i => ?_⟩
  · exact RingHom.ext fun r => DFunLike.congr_fun (e.apply_symm_apply (a i)) r
  · exact RingHom.ext (e.symm (a i)).commutes

end SectionConjecture.LogBound.LocalSplitting.Receiver.Pullback
