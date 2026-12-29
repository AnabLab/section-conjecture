import SectionConjecture.LogBound.LocalSplitting.PairRestriction

/-!
# The two ordered lists on the marked tape

Trperiod 982–1013 and trmark 437–483. A single change of algebraic
coefficients aligns the corrected tape with the labels of the packet.
Use the inverse of the actual division pairing to read the common
rows in their own order. Neither order is changed.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LocalSplitting.Receiver.PairPatch

open SAV AV OAI.NumberTheory.Transcendence LocalSplitting.Receiver.Pullback
open AlgebraicGeometry CategoryTheory Limits

attribute [local instance] PairPatch.ring PairPatch.alg

variable {k : Type} [Field k] {G : AbVar k} {T : OriginChart G}
  {X I : Type} {d : T.R} {s : X → T.R} {δ : I → T.R} (B : PairPatch T d s δ)
  (E : Type) [CommRing E] [Algebra (Localization.Away d) E]
  {Γ₀ Γ₁ : Type} (χ : k →+* qbar) (g : qbar ≃ₐ[ℚ] qbar)

local notation "ringC" => Cover B.plus.toRingHom E
local notation "inc" => algebraMap B.A ringC
local notation "π" => fromCover B.plus.toRingHom E
local notation "χ₀" => g.symm.toRingEquiv.toRingHom.comp χ

/-- The base and pair restrictions for both applications of
`assigned_ordered`, with the output of `compare_divisions_at`. -/
theorem ordered_pairs (hopen : IsOpenImmersion (pairMap T B.left B.right))
    {z z' : Localization.Away d →+* k} (hz : B.atOrigin.toRingHom.comp B.plus.toRingHom = z)
    (r₀ : Γ₀ ≃ Sol z E) (r₁ : Γ₁ ≃ Sol z' E) (pair : Sol z E ≃ Sol z' E)
    (v : T.R →ₐ[k] k) (b : Sol z E → ringC →+* qbar)
    (hl : ∀ x, (b x).comp ((inc).comp B.left.toRingHom) = (χ₀).comp v.toRingHom)
    (hr : ∀ x, (b x).comp ((inc).comp B.right.toRingHom) = (χ₀).comp T.origin.toRingHom)
    (hb : ∀ x, (b x).comp π = (χ₀).comp (pair x).toRingHom) :
    let a := fun i => (fibre B.plus.toRingHom B.atOrigin hz).symm (r₀ i)
    let lead := fun i => origin B.plus.toRingHom B.atOrigin χ (a i)
    let common := fun j => g.toRingEquiv.toRingHom.comp (b (pair.symm (r₁ j)))
    (∀ i, (lead i).comp π = χ.comp (r₀ i).toRingHom) ∧
    (∀ i j, (lead i).comp inc = (lead j).comp inc) ∧
    (∀ i, (common i).comp π = χ.comp (r₁ i).toRingHom) ∧
    ∀ i j, (common i).comp inc = (common j).comp inc := by
  intro a lead common
  refine ⟨fun i => ?_, B.arc_pair_restriction E χ a, fun i => ?_, fun i j => ?_⟩
  · exact origin_comp B.plus.toRingHom B.atOrigin χ (RingHom.id E) hz (r₀ i)
  · let x := pair.symm (r₁ i)
    change g.toRingEquiv.toRingHom.comp ((b x).comp π) = _
    rw [hb, show pair x = r₁ i from pair.apply_symm_apply _]
    exact RingHom.ext fun y => g.apply_symm_apply _
  · have he := B.common_pair_restriction E χ₀ hopen v b hl hr
    exact congrArg g.toRingEquiv.toRingHom.comp (he (pair.symm (r₁ i)) (pair.symm (r₁ j)))

end SectionConjecture.LogBound.LocalSplitting.Receiver.PairPatch
