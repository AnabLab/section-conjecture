import SectionConjecture.LogBound.LocalSplitting.PairRestriction

/-!
# A lift of a fixed pair is determined by its marked index

Trperiod 982–1013. This lets independently chosen paired lifts on
different levels use the same common centre.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LocalSplitting.Receiver.PairPatch

open SAV AV OAI.NumberTheory.Transcendence LocalSplitting.Receiver.Pullback
open AlgebraicGeometry CategoryTheory Limits

attribute [local instance] PairPatch.ring PairPatch.alg

variable {k : Type} [Field k] {G : AbVar k} {T : OriginChart G}
  {X I : Type} {d : T.R} {s : X → T.R} {δ : I → T.R} (B : PairPatch T d s δ)
  (E : Type) [CommRing E] [Algebra (Localization.Away d) E] (χ : k →+* qbar)

local notation "ringC" => Cover B.plus.toRingHom E
local notation "inc" => algebraMap B.A ringC

/-- The restrictions to the two arguments and to the cover suffice. -/
theorem same_common (hopen : IsOpenImmersion (pairMap T B.left B.right))
    (v : T.R →ₐ[k] k) (b b' : ringC →+* qbar)
    (hl : b.comp ((inc).comp B.left.toRingHom) = χ.comp v.toRingHom)
    (hr : b.comp ((inc).comp B.right.toRingHom) = χ.comp T.origin.toRingHom)
    (hl' : b'.comp ((inc).comp B.left.toRingHom) = χ.comp v.toRingHom)
    (hr' : b'.comp ((inc).comp B.right.toRingHom) = χ.comp T.origin.toRingHom)
    (hcov : b.comp (fromCover B.plus.toRingHom E) = b'.comp (fromCover B.plus.toRingHom E)) :
    b = b' := by
  let p₁ : Bool → ringC →+* qbar := fun t => if t then b else b'
  have hp := B.common_pair_restriction E χ hopen v p₁
    (by rintro (_ | _); exact hl'; exact hl)
    (by rintro (_ | _); exact hr'; exact hr) true false
  let := B.plus.toRingHom.toAlgebra
  exact Algebra.TensorProduct.ringHom_ext hp hcov

end SectionConjecture.LogBound.LocalSplitting.Receiver.PairPatch
