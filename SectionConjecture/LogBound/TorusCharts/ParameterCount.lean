import SectionConjecture.LogBound.Extension.Algebraic
import SectionConjecture.LogBound.TorusCharts.EtaleUnits
import SectionConjecture.PartI.ChartSmooth

/-!
# Counting the scalar torus coordinates

The number is the relative dimension of the affine space over the
chart of the abelian variety, plus the dimension of the variety.
For the universal extension this gives the double dimension of §12.
-/

set_option autoImplicit false

open SAV CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace SectionConjecture.LogBound.TorusCharts

noncomputable section

open AV Vertical MvPolynomial

variable {k : Type} [Field k] {A : Type} [CommRing A] [Algebra k A] {n : ℕ}

private theorem polynomial_dim (R : Type) [CommRing R] (m : ℕ) :
    SmoothOfRelativeDimension m (Sp.map (algebraMap R (MvPolynomial (Fin m) R))) := by
  apply HasRingHomProperty.Spec_iff.mpr
  exact RingHom.locally_of (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := m)) _
    ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap _).mpr inferInstance)

private theorem chart_count [Algebra.Smooth k A] (u : A →ₐ[k] k)
    (h : ∀ x, (Sp.map (algebraMap k A)).rdim x = n) : dimensionAt u = n := by
  obtain ⟨d, z, hd, -, -, he⟩ := parameters u
  let f := (algebraMap A (Localization.Away d)).comp (eval₂Hom (algebraMap k A) z)
  let i := algebraMap A (Localization.Away d)
  let q := Sp.map (algebraMap k A)
  let g := Sp.map (algebraMap k (MvPolynomial (Fin (dimensionAt u)) k))
  have : Etale (Sp.map f) := HasRingHomProperty.Spec_iff.mpr he
  have : IsOpenImmersion (Sp.map i) := by unfold i Sp.map; infer_instance
  have : Smooth q := HasRingHomProperty.Spec_iff.mpr
    (RingHom.smooth_algebraMap.mpr (inferInstance : Algebra.Smooth k A))
  have hg : SmoothOfRelativeDimension (dimensionAt u) g := polynomial_dim _ _
  have : Smooth g := SmoothOfRelativeDimension.smooth (dimensionAt u) g
  have e : Sp.map f ≫ g = Sp.map i ≫ q := by
    dsimp only [g, q]
    rw [← Sp.map_comp, ← Sp.map_comp]
    exact congrArg Sp.map (RingHom.ext fun a => by
      simp only [f, RingHom.comp_apply, MvPolynomial.algebraMap_eq, eval₂Hom_C, i])
  let x : Sp (Localization.Away d) :=
    ⟨RingHom.ker (IsLocalization.Away.lift d (show IsUnit (u.toRingHom d) from
      isUnit_iff_ne_zero.mpr hd) : Localization.Away d →+* k), RingHom.ker_isPrime _⟩
  have hr := congrArg (fun t => Scheme.Hom.rdim t x) e
  rw [Scheme.Hom.rdim_comp, Scheme.Hom.rdim_comp, Scheme.Hom.rdim_of_etale (Sp.map f),
    Scheme.Hom.rdim_of_etale (Sp.map i), zero_add, zero_add,
    (Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mp hg).2] at hr
  exact hr.trans (h _)

variable {G : AbVar k}

/-- The polynomial algebra of the vector coordinates over any
affine chart of the abelian variety is smooth. -/
theorem extension_smooth (C : Chart G) (n : ℕ) : Algebra.Smooth k (MvPolynomial (Fin n) C.R) := by
  have := C.smooth
  have hs : Smooth (Sp.map (algebraMap k (MvPolynomial (Fin n) C.R))) := by
    rw [IsScalarTower.algebraMap_eq k C.R (MvPolynomial (Fin n) C.R), Sp.map_comp]
    have : Smooth (Sp.map (algebraMap k C.R)) :=
      HasRingHomProperty.Spec_iff.mpr (RingHom.smooth_algebraMap.mpr C.smooth)
    have : Smooth (Sp.map (algebraMap C.R (MvPolynomial (Fin n) C.R))) :=
      (polynomial_dim C.R n).smooth
    infer_instance
  exact RingHom.smooth_algebraMap.mp (HasRingHomProperty.Spec_iff.mp hs)

/-- The relative dimension at any proposed centre of the extension
is independent of the affine chart, section and point. -/
theorem extension_count (C : Chart G) (u : MvPolynomial (Fin n) C.R →ₐ[k] k) :
    dimensionAt u = n + (model G).dim := by
  have := C.smooth
  let q := Sp.map (algebraMap k C.R)
  let p := Sp.map (algebraMap C.R (MvPolynomial (Fin n) C.R))
  have h : SmoothOfRelativeDimension n p := polynomial_dim _ _
  have : Smooth p := SmoothOfRelativeDimension.smooth n p
  have : Smooth q := HasRingHomProperty.Spec_iff.mpr (RingHom.smooth_algebraMap.mpr C.smooth)
  have eq : Sp.map (algebraMap k (MvPolynomial (Fin n) C.R)) = p ≫ q := by
    rw [IsScalarTower.algebraMap_eq k C.R (MvPolynomial (Fin n) C.R), Sp.map_comp]
  have := extension_smooth C n
  have : GrpObj (Over.mk G.sch.hom) := G.group
  have : Smooth G.sch.hom := smooth_of_grpObj _
  apply chart_count u
  intro x
  rw [eq, Scheme.Hom.rdim_comp, (Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mp h).2]
  congr 1
  change (spec k C.R).hom.rdim (p x) = _
  rw [← C.inclusion.w, Scheme.Hom.rdim_comp, Scheme.Hom.rdim_of_etale, zero_add]
  have : IrreducibleSpace G.sch.left :=
    GeometricallyIrreducible.irreducibleSpace G.sch.hom (fun _ _ => isOpen_discrete _)
  have hd := (G.sch.hom.smoothAt (C.inclusion.left (p x))).rdim_eq_of_irreducible
  rw [model_dimension] at hd
  exact_mod_cast hd

end
end SectionConjecture.LogBound.TorusCharts
