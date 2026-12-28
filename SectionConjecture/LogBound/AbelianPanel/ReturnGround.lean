import SectionConjecture.LogBound.AbelianPanel.EmbeddingDivision
import OAI.NumberTheory.Transcendence.MixedTate.AV.CoverageFpqc
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Recovering the source embedding of the nominated algebraic data

A complex embedding need not be surjective on the entire complex field.
Every algebraic coordinate at the target nevertheless has a unique
preimage. Choose the source embedding on the whole algebraic field
before looking at any root, basis, degree or digit band.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.ZilberPink.Availability
open PeriodBounds MarkedSystems

namespace SectionConjecture.LogBound.AbelianPanel

section

open Polynomial

/-- Factor the prescribed algebraic embedding through the return. -/
theorem lift_algebraic_embedding {k : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
    (φ : ℂ →+* ℂ) (τ : k →+* ℂ) : ∃ σ : k →+* ℂ, φ.comp σ = τ := by
  have h : τ.toRatAlgHom.fieldRange ≤ φ.toRatAlgHom.fieldRange := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨P, hP, he⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).isIntegral
    apply (IsAlgClosed.splits _).mem_range_of_isRoot (i := φ)
      (hP.map (algebraMap ℚ ℂ)).ne_zero
    rw [map_map, RingHom.ext_rat (φ.comp (algebraMap ℚ ℂ)) (algebraMap ℚ ℂ),
      IsRoot, eval_map, ← aeval_def]
    change aeval (τ.toRatAlgHom x) P = 0
    rw [aeval_algHom_apply, aeval_def, he, map_zero]
  let e := φ.toRatAlgHom.equivFieldRange
  let f := (IntermediateField.inclusion h).comp τ.toRatAlgHom.equivFieldRange.toAlgHom
  let σ := e.symm.toAlgHom.comp f
  exact ⟨σ.toRingHom, RingHom.ext fun x => congrArg Subtype.val (e.apply_symm_apply (f x))⟩

end

/-- Work over separate fields here, so the scalar structure is the
given embedding even when both fields will later be complex. -/
theorem injective_field_points {K L : Type} [Field K] [Field L] (φ : K →+* L)
    {X : Scheme.{0}} : Function.Injective (fun x : X.pt K => x.map φ) := by
  letI : Algebra K L := φ.toAlgebra
  exact FF.injective_map (R := K) (B := L) (X := X)

variable {H : Hall} {k : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]

/-- The same inverse embedding works for all maps of the affine chart.
The base equality and the source evaluation are consequences of their
target counterparts. -/
theorem return_ground (p : EmbeddingReturn H) (u : Sp k ⟶ Sp H.E)
    (τ : k →+* ℂ) (ht : u.pt (Sp.pt τ) = base H) :
    ∃ σ : k →+* ℂ, p.φ.comp σ = τ ∧ u.pt (Sp.pt σ) = base H ∧
      ∀ f : H.A →+* k, H.eval p.y = τ.comp f → H.eval p.x = σ.comp f := by
  obtain ⟨σ, via⟩ := lift_algebraic_embedding p.φ τ
  refine ⟨σ, via, ?_, ?_⟩
  · apply injective_field_points p.φ
    dsimp only
    rw [← Scheme.pt.pt_map, Sp.pt_map, via, ht, base_return]
  · intro f hf
    apply RingHom.ext
    intro x
    apply p.φ.injective
    change (p.φ.comp (H.eval p.x)) x = (p.φ.comp σ) (f x)
    rw [p.via, hf, via] <;> rfl

/-- Equality can be reflected through the very same complex embedding. -/
theorem injective_return {G : AGp (Sp H.E)} (p : EmbeddingReturn H) :
    Function.Injective (G.map p.φ (base_return p)) := by
  intro x y h
  apply AGp.pt.ext
  apply injective_field_points p.φ
  exact congrArg (fun z : G.pt (base H) => z.val) h

end SectionConjecture.LogBound.AbelianPanel
