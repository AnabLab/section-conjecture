import SectionConjecture.LogBound.LocalSplitting.PairPatch
import SectionConjecture.LogBound.LocalSplitting.ReceiverPullback

/-!
# The fixed pair point at the start of the arc

Trperiod 982–1013 and trmean 316–323. The complex reading of the
arc starts at the pair origin for every lift, after undoing the
automorphism used to write the ordinary tape.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LocalSplitting.Receiver.PairPatch

open SAV AV OAI.NumberTheory.Transcendence LocalSplitting.Receiver.Pullback

attribute [local instance] PairPatch.ring PairPatch.alg

variable {k : Type} [Field k] [Algebra k ℂ] {G : AbVar k} {T : OriginChart G}
  {X I : Type} {d : T.R} {s : X → T.R} {δ : I → T.R} (B : PairPatch T d s δ)
  (E : Type) [CommRing E] [Algebra (Localization.Away d) E]

local notation "ringC" => Cover B.plus.toRingHom E
local notation "inc" => algebraMap B.A ringC

/-- A single complex point works for every arc lift in the comparison.
Its two restrictions read the origin on the original chart. -/
theorem arc_reading (τ : qbar →+* ℂ) (φ : k →+* qbar)
    (hφ : algebraMap k ℂ = τ.comp φ) (g : qbar ≃ₐ[ℚ] qbar) :
    ∃ x : B.A →ₐ[k] ℂ,
      (∀ a : Sol B.atOrigin.toRingHom ringC,
        let χ := g.symm.toRingEquiv.toRingHom.comp φ
        let qa := origin B.plus.toRingHom B.atOrigin χ a
        ((τ.comp g.toRingEquiv.toRingHom).comp qa).comp inc = x.toRingHom) ∧
      x.comp B.right = T.atZero ℂ ∧ x.comp B.left = T.atZero ℂ := by
  refine ⟨(Algebra.ofId k ℂ).comp B.atOrigin, ?_, ?_, ?_⟩
  · intro a χ qa
    refine RingHom.ext fun r => ?_
    change τ (g (g.symm (φ (a (inc r))))) = algebraMap k ℂ (B.atOrigin r)
    rw [g.apply_symm_apply, Sol.commutes, hφ]
    rfl
  · rw [AlgHom.comp_assoc, B.pointR]
    rfl
  · rw [AlgHom.comp_assoc, B.pointL]
    rfl

end SectionConjecture.LogBound.LocalSplitting.Receiver.PairPatch
