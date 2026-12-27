import SectionConjecture.LogBound.SeedEstimates.DeskList
import SectionConjecture.LogBound.SeedEstimates.GenericDesk
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PeriodSystem

/-!
# A generic marking on the original ordinary chart

For #2721 and #2719. The algebraic centre of the stationary chart
cannot serve as the generic point. Change its mark while keeping its
coefficient ring and all its coordinates. The map of the generic desk
back to the scalar field and its embedding in the complex numbers are
fixed before the detector choices and the finite marking list.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
open Function

variable {E : Type} [Field E]

/-- Given a chart embedded in the scalar function field and a complex
embedding respecting its constants, use the image of its fraction
field as the coefficient field. The change of mark is the identity
on regular functions. -/
theorem generic_desk (H : Hall) (f : H.A →+* E) (hf : Injective f)
    (τ : E →+* ℂ) (he : ∀ a : H.E, τ (f (algebraMap H.E H.A a)) = a.val) :
    ∃ (F : IntermediateField ℚ ℂ) (D : Desk F) (σ : F →+* E) (u : Pass D H),
      Bijective u.ψ ∧ (letI := D.val.toAlgebra; IsFractionRing D.A F) ∧
      (∀ a, σ (D.val (u.ψ a)) = f a) ∧ ∀ z, τ (σ z) = z.val := by
  let U : Hall := { H with a := ⟨τ.comp f, he⟩ }
  have inj : Injective U.a := τ.injective.comp hf
  obtain ⟨F, ⟨V, v, iv, eq, alg⟩, same, frac⟩ := principal.of_generic U inj
  change V = U at same
  subst V
  let D : Desk F := ⟨U, v, iv, eq, alg⟩
  let w : Hom D H := ⟨RingHom.id H.A, le_rfl, fun _ => rfl⟩
  obtain ⟨u, hu⟩ := w.exists_pass
  have hw : u.ψ = w.ψ := congrArg Hom.ψ hu
  let := v.toAlgebra
  have : IsFractionRing H.A F := frac
  let σ : F →+* E := IsFractionRing.lift hf
  refine ⟨F, D, σ, u, ?_, frac, ?_, ?_⟩
  · rw [hw]
    exact bijective_id
  · intro a
    rw [hw]
    exact IsFractionRing.lift_algebraMap hf a
  · intro z
    obtain ⟨x, y, _, rfl⟩ := IsFractionRing.div_surjective H.A z
    rw [map_div₀, map_div₀]
    have hv (a : H.A) : τ (σ (algebraMap H.A F a)) = ((algebraMap H.A F a : F) : ℂ) :=
      (congrArg τ (IsFractionRing.lift_algebraMap hf a)).trans (eq a).symm
    rw [hv, hv]
    rfl

/-- The reference mark of the chosen desk, or of any principal
refinement of it, reads the map of `DeskList.on_spread` at the
specified complex embedding of the marking field. -/
theorem generic_mark {F : IntermediateField ℚ ℂ} (D : Desk F)
    (σ : F →+* E) (τ : E →+* ℂ) (hs : ∀ z, τ (σ z) = z.val)
    {B : Type} [CommRing B] (e : B →+* E) (v : D.A →+* B)
    (hv : ∀ a, e (v a) = σ (D.val a)) :
    D.eval D.zero = (τ.comp e).comp v := by
  rw [Hall.eval, Hall.loc_zero]
  ext a
  change D.a a = τ (e (v a))
  rw [hv, hs, D.eq]

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
