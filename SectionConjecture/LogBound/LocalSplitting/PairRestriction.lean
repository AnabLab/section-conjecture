import SectionConjecture.LogBound.LocalSplitting.PairPatch
import SectionConjecture.LogBound.LocalSplitting.ReceiverPullback

/-!
# Agreement of the pair restrictions across the marking order

Trperiod 982–1013 and trmean 316–323. The common readings agree on
both arguments of the open pair chart. The arc readings all lie
over its origin. In each case the pair point is independent of
the chosen lift.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LocalSplitting.Receiver.PairPatch

open SAV AV OAI.NumberTheory.Transcendence LocalSplitting.Receiver.Pullback
open AlgebraicGeometry CategoryTheory Limits

attribute [local instance] PairPatch.ring PairPatch.alg

variable {k : Type} [Field k] {G : AbVar k} {T : OriginChart G}
  {X I : Type} {d : T.R} {s : X → T.R} {δ : I → T.R} (B : PairPatch T d s δ)
  (E : Type) [CommRing E] [Algebra (Localization.Away d) E]
  {Γ : Type} (χ : k →+* qbar)

local notation "ringC" => Cover B.plus.toRingHom E
local notation "inc" => algebraMap B.A ringC

/-- The two restrictions in the comparison determine the point on
the whole pair chart, even after further localization. -/
theorem common_pair_restriction (hopen : IsOpenImmersion (pairMap T B.left B.right))
    (v : T.R →ₐ[k] k) (p₁ : Γ → ringC →+* qbar)
    (hl : ∀ t, (p₁ t).comp ((inc).comp B.left.toRingHom) = χ.comp v.toRingHom)
    (hr : ∀ t, (p₁ t).comp ((inc).comp B.right.toRingHom) = χ.comp T.origin.toRingHom) :
    ∀ t t', (p₁ t).comp inc = (p₁ t').comp inc := by
  intro t t'
  have h : Sp.map ((p₁ t).comp inc) = Sp.map ((p₁ t').comp inc) := by
    apply (cancel_mono (pairMap T B.left B.right)).mp
    apply pullback.hom_ext
    · simp only [Category.assoc, pairMap_fst, ← Sp.map_comp_assoc, RingHom.comp_assoc, hl]
    · simp only [Category.assoc, pairMap_snd, ← Sp.map_comp_assoc, RingHom.comp_assoc, hr]
  simpa only [Sp.pre_map] using congrArg Sp.pre h

/-- The arc readings at any family of lifts agree on the pair chart. -/
theorem arc_pair_restriction (a : Γ → Sol B.atOrigin.toRingHom ringC) :
    let p₁ := fun t => origin B.plus.toRingHom B.atOrigin χ (a t)
    ∀ t t', (p₁ t).comp inc = (p₁ t').comp inc := by
  intro p₁ t t'
  exact RingHom.ext fun x =>
    congrArg χ (((a t).commutes x).trans ((a t').commutes x).symm)

end SectionConjecture.LogBound.LocalSplitting.Receiver.PairPatch
