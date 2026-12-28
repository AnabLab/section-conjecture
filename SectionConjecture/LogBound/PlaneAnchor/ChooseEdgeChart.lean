import SectionConjecture.LogBound.PlaneAnchor.EtaleEdgeChart
import SectionConjecture.LogBound.MarkedCharts.EtaleComponent

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Transport

open AlgebraicGeometry
open OAI.AlgebraicGeometry.ZilberPink Tangent
open OAI.NumberTheory.Transcendence

/-- Retain a pointed component of an affine étale chart of the whole family,
with the original parameter, before shortening the two section rays. -/
theorem choose_edge_chart {R W B : Type} [CommRing R] [CommRing W] [CommRing B]
    (F : Edge R W) (f : F.A →+* B) [Etale (Sp.map f)]
    (x : R →+* ℂ) (u : B →+* ℂ) (hu : u.comp f = x.comp F.base) :
    Nonempty (EtaleEdgeChart F f x u) := by
  have hf : f.Etale := (HasRingHomProperty.Spec_iff (P := @Etale)).mp ‹_›
  let g := Polynomial.eval₂RingHom (algebraMap ℚ F.A) F.t
  have h₀ : (algebraMap ℚ (Polynomial ℚ)).Smooth := RingHom.smooth_algebraMap.mpr
    (Algebra.Smooth.of_equiv (MvPolynomial.uniqueAlgEquiv ℚ Unit))
  have hfs := ((RingHom.etale_iff_formallyUnramified_and_smooth f).mp hf).2
  obtain ⟨P, q, hd, he, hq⟩ :=
    MarkedCharts.domain_component _ ((h₀.comp F.smooth).comp hfs) u
  let i := Ideal.Quotient.mk P
  let A := B ⧸ P
  let _ : Algebra ℚ A := ((i.comp f).comp (algebraMap ℚ F.A)).toAlgebra
  let t : A := i (f F.t)
  have heval : Polynomial.eval₂RingHom (algebraMap ℚ A) t = (i.comp f).comp g :=
    Polynomial.ringHom_ext (fun a => (Polynomial.eval₂_C _ _).trans
      (congrArg (fun y => i (f y)) (Polynomial.eval₂_C _ _)).symm) (by simp [g, t])
  have hsm : (Polynomial.eval₂RingHom (algebraMap ℚ A) t).Smooth := by
    rw [heval]
    exact F.smooth.comp (hfs.comp ((RingHom.etale_iff_formallyUnramified_and_smooth _).mp he).2)
  have ht : t ≠ 0 := by
    intro h0
    let _ := (Polynomial.eval₂RingHom (algebraMap ℚ A) t).toAlgebra
    have : Algebra.Smooth (Polynomial ℚ) A := hsm
    have hX : Polynomial.X ∈ nonZeroDivisors (Polynomial ℚ) :=
      mem_nonZeroDivisors_of_ne_zero Polynomial.X_ne_zero
    have := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := A) hX
    apply one_ne_zero (α := A)
    apply this
    change Polynomial.X • (1 : A) = Polynomial.X • (0 : A)
    rw [smul_zero, Algebra.smul_def, mul_one]
    change Polynomial.eval₂ (algebraMap ℚ A) t Polynomial.X = 0
    rw [Polynomial.eval₂_X, h0]
  let V := Localization.Away t
  have : IsDomain V := IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors ht)
  let E : Edge ℂ V :=
    { A := A
      t := t
      base := q
      loc := algebraMap A V
      smooth := hsm
      zero := by
        change q (i (f F.t)) = 0
        rw [← RingHom.comp_apply q i, hq, ← RingHom.comp_apply, hu, RingHom.comp_apply,
          F.zero, map_zero]
      away := by
        convert (Localization.isLocalization : IsLocalization.Away t V)
        exact Algebra.algebra_ext _ _ fun _ => rfl
      conn := inferInstance }
  have k : x.comp F.base = E.base.comp (i.comp f) := by
    rw [← hu, ← RingHom.comp_assoc]
    exact congrArg (·.comp f) hq.symm
  exact ⟨{ V := V
           edge := E
           i := i
           square := E.square (i.comp f) x 1 (by simp [E, t]) k
           point := hq
           ambient := rfl
           face := rfl
           strict := rfl
           etale := HasRingHomProperty.Spec_iff.mpr
             (RingHom.Etale.stableUnderComposition _ _ hf he) }⟩

end SectionConjecture.LogBound.PlaneAnchor.Transport
