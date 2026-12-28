import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Ideal.Quotient.Operations

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Adjoint

open MvPolynomial

/-- The equation and the normalized coordinates represent the plane chart
on all test rings. Recover its exact presentation on sections. -/
theorem chart_presentation {A R : Type} [CommRing A] [CommRing R]
    (φ : A →+* R) (v : Fin 2 → R) (F : MvPolynomial (Fin 2) A)
    (eq : eval₂Hom φ v F = 0)
    (points : ∀ (B : Type) [CommRing B] (ψ : A →+* B) (w : Fin 2 → B),
      eval₂Hom ψ w F = 0 → ∃! u : R →+* B, u.comp φ = ψ ∧ u ∘ v = w) :
    Function.Surjective (eval₂Hom φ v) ∧
      RingHom.ker (eval₂Hom φ v) = Ideal.span {F} := by
  let I := Ideal.span {F}
  let q := Ideal.Quotient.mk I
  have hqF (p : MvPolynomial (Fin 2) A) : q p = 0 ↔ p ∈ I := Ideal.Quotient.eq_zero_iff_mem
  have hq : eval₂Hom (q.comp C) (q ∘ X) F = 0 := by
    have hqe : eval₂Hom (q.comp C) (q ∘ X) = q := by
      apply MvPolynomial.ringHom_ext
      · intro a
        rw [eval₂Hom_C, RingHom.comp_apply]
      · intro i
        rw [eval₂Hom_X', Function.comp_apply]
    rw [hqe, hqF]
    exact Ideal.subset_span (Set.mem_singleton F)
  obtain ⟨u, ⟨hu1, hu2⟩, -⟩ := points _ (q.comp C) (q ∘ X) hq
  have hu : u.comp (eval₂Hom φ v) = q := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply, eval₂Hom_C]
      exact RingHom.congr_fun hu1 a
    · intro i
      rw [RingHom.comp_apply, eval₂Hom_X']
      exact congrFun hu2 i
  have hle : I ≤ RingHom.ker (eval₂Hom φ v) := by
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    exact eq
  have hker : RingHom.ker (eval₂Hom φ v) = I := by
    refine le_antisymm (fun p hp => ?_) hle
    rw [← hqF, ← hu, RingHom.comp_apply, RingHom.mem_ker.mp hp, map_zero]
  refine ⟨?_, hker⟩
  let e := Ideal.Quotient.lift I (eval₂Hom φ v) fun p hp => RingHom.mem_ker.mp (hle hp)
  have he (p : MvPolynomial (Fin 2) A) : e (q p) = eval₂Hom φ v p :=
    Ideal.Quotient.lift_mk I _ _
  have hid : e.comp u = RingHom.id R := by
    obtain ⟨u', -, huniq⟩ := points R φ v eq
    have h1 : (e.comp u).comp φ = φ ∧ (e.comp u) ∘ v = v := by
      constructor
      · ext a
        have h := RingHom.congr_fun hu1 a
        rw [RingHom.comp_apply, RingHom.comp_apply] at h
        rw [RingHom.comp_apply, RingHom.comp_apply, h, he, eval₂Hom_C]
      · funext i
        have h := congrFun hu2 i
        rw [Function.comp_apply, Function.comp_apply] at h
        rw [Function.comp_apply, RingHom.comp_apply, h, he, eval₂Hom_X']
    have h2 : (RingHom.id R).comp φ = φ ∧ (RingHom.id R) ∘ v = v := ⟨rfl, rfl⟩
    exact (huniq _ h1).trans (huniq _ h2).symm
  intro r
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (u r)
  refine ⟨p, ?_⟩
  rw [← he, show q p = u r from hp]
  exact RingHom.congr_fun hid r

end SectionConjecture.LogBound.PlaneAnchor.Adjoint
