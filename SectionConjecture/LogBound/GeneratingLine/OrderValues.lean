import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.RingHom.Unramified

/-!
# Regular models of the chosen orderings

Trmark 95–119. At a fixed generic point of the scalar base each
ordering lives in a finite extension of the scalar function field.
Record finitely many values that suffice to extend the entire
ordering ring to any common regular model that contains them.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.GeneratingLine

open scoped TensorProduct

variable {R T K Ω : Type} [CommRing R] [CommRing T] [Field K] [Field Ω]
    [Algebra R K] [Algebra K Ω] (i : R →+* T) (x : T →+* Ω)

private theorem algebraic_value (hi : i.Etale)
    (hx : x.comp i = (algebraMap K Ω).comp (algebraMap R K)) (t : T) :
    IsAlgebraic K (x t) := by
  let := i.toAlgebra
  have : Algebra.Etale R T := hi.toAlgebra
  let := ((algebraMap K Ω).comp (algebraMap R K)).toAlgebra
  have : IsScalarTower R K Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let φ : T →ₐ[R] Ω := { x with commutes' := RingHom.congr_fun hx }
  let ψ := Algebra.TensorProduct.liftEquivRight R K T Ω φ
  have : Module.Finite K (K ⊗[R] T) := Algebra.FormallyUnramified.finite_of_free _ _
  have a := (Algebra.IsIntegral.isIntegral (R := K) ((1 : K) ⊗ₜ[R] t)).map ψ
  simpa [ψ, φ] using a.isAlgebraic

/-- The request precedes the choice of the new spread. Any étale
model containing the requested values over the given base admits
a comparison preserving the point on all elements of the ordering. -/
theorem order_values (hi : i.Etale)
    (hx : x.comp i = (algebraMap K Ω).comp (algebraMap R K)) :
    ∃ s : Set Ω, s.Finite ∧ (∀ a ∈ s, IsAlgebraic K a) ∧
      ∀ {B : Type} [CommRing B] (u : R →+* B) (v : B →+* Ω),
        u.Etale → Function.Injective v →
        v.comp u = (algebraMap K Ω).comp (algebraMap R K) → s ⊆ Set.range v →
        ∃ h : T →+* B, h.Etale ∧ h.comp i = u ∧ v.comp h = x := by
  let := i.toAlgebra
  have : Algebra.Etale R T := hi.toAlgebra
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := R) (A := T)
  refine ⟨x '' (s : Set T), s.finite_toSet.image _, ?_, ?_⟩
  · rintro _ ⟨t, -, rfl⟩
    exact algebraic_value i x hi hx t
  intro B _ u v hu hv eq reg
  let := u.toAlgebra
  let := ((algebraMap K Ω).comp (algebraMap R K)).toAlgebra
  let X : T →ₐ[R] Ω := { x with commutes' := RingHom.congr_fun hx }
  let V : B →ₐ[R] Ω := { v with commutes' := RingHom.congr_fun eq }
  have all : ⊤ ≤ V.range.comap X := by
    rw [← hs]
    exact Algebra.adjoin_le fun t ht => reg ⟨t, ht, rfl⟩
  let H := X.codRestrict V.range fun t => all (show t ∈ (⊤ : Subalgebra R T) from trivial)
  let e := AlgEquiv.ofInjective V hv
  let h := e.symm.toAlgHom.comp H
  have hbase : h.toRingHom.comp i = u := RingHom.ext h.commutes
  refine ⟨h.toRingHom, ?_, hbase, RingHom.ext fun t => ?_⟩
  · have a : (h.toRingHom.comp i).Etale := hbase.symm ▸ hu
    let := h.toRingHom.toAlgebra
    exact ⟨RingHom.FormallyEtale.of_comp hi.formallyUnramified a.toAlgebra.formallyEtale,
      RingHom.FinitePresentation.of_comp_finiteType i a.toAlgebra.finitePresentation
        (RingHom.FiniteType.of_finitePresentation hi.toAlgebra.finitePresentation)⟩
  · exact congrArg Subtype.val (e.apply_symm_apply (H t))

end SectionConjecture.LogBound.SeedEstimates.GeneratingLine
