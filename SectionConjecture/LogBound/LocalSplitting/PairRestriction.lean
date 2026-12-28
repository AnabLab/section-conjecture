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

/-- A point of the receiver cover over `χ` is determined by its two arguments and by its
restriction to `E`. -/
theorem eq_of_restrictions (hopen : IsOpenImmersion (pairMap T B.left B.right))
    (v : T.R →ₐ[k] k) {q q' : ringC →+* qbar}
    (hl : q.comp ((inc).comp B.left.toRingHom) = χ.comp v.toRingHom)
    (hl' : q'.comp ((inc).comp B.left.toRingHom) = χ.comp v.toRingHom)
    (hr : q.comp ((inc).comp B.right.toRingHom) = χ.comp T.origin.toRingHom)
    (hr' : q'.comp ((inc).comp B.right.toRingHom) = χ.comp T.origin.toRingHom)
    (hE : q.comp (fromCover B.plus.toRingHom E) = q'.comp (fromCover B.plus.toRingHom E)) :
    q = q' := by
  have h : q.comp inc = q'.comp inc :=
    B.common_pair_restriction E χ hopen v (fun b : Bool => bif b then q else q')
      (Bool.forall_bool.mpr ⟨hl', hl⟩) (Bool.forall_bool.mpr ⟨hr', hr⟩) true false
  let := B.plus.toRingHom.toAlgebra
  refine RingHom.ext fun x => ?_
  induction x using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | tmul a e =>
    have ha : q (a ⊗ₜ 1) = q' (a ⊗ₜ 1) := DFunLike.congr_fun h a
    have he : q (1 ⊗ₜ e) = q' (1 ⊗ₜ e) := DFunLike.congr_fun hE e
    rw [← mul_one a, ← one_mul e, ← Algebra.TensorProduct.tmul_mul_tmul, map_mul, map_mul, ha, he]

end SectionConjecture.LogBound.LocalSplitting.Receiver.PairPatch
