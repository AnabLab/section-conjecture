/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SectionConjecture.LogBound.PlaneAnchor.ProjectionAxis
import SectionConjecture.LogBound.PlaneAnchor.ConnectedModel
import OAI.NumberTheory.Transcendence.Geo.Proj.Dimension
import OAI.NumberTheory.Transcendence.Geo.Proj.Normalization
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.LinearAlgebra.FreeModule.PID

/-! # The finite free algebra of the abscissa

The map [s₂ : s₁] of the smooth curve is surjective by dimension. On the
chart s₁ ≠ 0 its section ring is therefore a finite torsion-free module over
K[x], where x is the pullback of the standard affine coordinate.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor

open AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence

variable {K : Type} [Field K] {n : ℕ}

namespace JoiningSection

variable {C : SchFT K} {P Q : C.ratPt} (J : JoiningSection C P Q n)
  [Fintype J.ι] (c : (Fin n → J.ι) → K)

/-- The open of the source used by both the axis and the plane. -/
abbrev axisOpen : C.X.Opens := C.X.unitOpen (J.planeSection c)

/-- Regular functions on the moving chart of the smooth source. -/
abbrev axisRing := Γ(C.X, J.axisOpen c)

variable {J c} {d : (Fin n → J.ι) → K}
  (h : (J.L ^ n).Generates (J.axisPair c d))

theorem preimage_axisChart :
    (axisMap h).hom ⁻¹ᵁ PSpace.relChart (Sp K) (1 : Fin 2) = J.axisOpen c :=
  h.preimage_relChart C.π 1

/-- A finite map from our curve to the projective line is onto. -/
theorem axisMap_surjective [Smooth C.π] [IsProjective C.π] [IrreducibleSpace C.X]
    (hd : ∀ z, C.π.rdim z = 1) (hn : 0 < n) : Surjective (axisMap h).hom := by
  have : IsFinite (prod.lift C.π h.hom) := axisMap_finite h hn
  change Surjective (prod.lift C.π h.hom)
  refine Scheme.Hom.surjective_of_dim_finite _ (d := 1) ?_ ?_
  · let z : C.X := Classical.ofNonempty
    simpa only [hd z] using (C.π.rdim_eq_dim z).le
  · simp [PSpace.dim]

/-- The standard affine coordinate ring of the line, with denominator Z. -/
def axisChartEquiv (K : Type) [Field K] :
    Polynomial K ≃+* Γ(Sp K ⨯ PSpace (Fin 2), PSpace.relChart (Sp K) (1 : Fin 2)) := by
  letI : Unique {j : Fin 2 // j ≠ 1} :=
    { default := ⟨0, by decide⟩
      uniq := by
        rintro ⟨j, hj⟩
        fin_cases j
        · rfl
        · exact (hj rfl).elim }
  exact (MvPolynomial.uniqueAlgEquiv K {j : Fin 2 // j ≠ 1}).symm.toRingEquiv.trans
    (PSpace.relChartSpecEquiv (CommRingCat.of K) (1 : Fin 2))

theorem axisChartEquiv_X :
    axisChartEquiv K Polynomial.X = PSpace.relRatio (Sp K) (1 : Fin 2) 0 := by
  let i : {j : Fin 2 // j ≠ 1} := ⟨0, by decide⟩
  change PSpace.relChartSpecEquiv (CommRingCat.of K) (1 : Fin 2)
    (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X i) Polynomial.X) = _
  rw [Polynomial.eval₂_X]
  exact PSpace.relChartSpecEquiv_X (CommRingCat.of K) (1 : Fin 2) i

/-- Pullback along [s₂ : s₁] on the fixed source open. -/
def axisAlgebraMap : Polynomial K →+* J.axisRing c :=
  ((axisMap h).hom.appLE _ _ (preimage_axisChart h).ge).hom.comp
    (axisChartEquiv K).toRingHom

theorem axisAlgebraMap_X :
    axisAlgebraMap h Polynomial.X =
      (axisMap h).hom.appLE _ _ (preimage_axisChart h).ge
        (PSpace.relRatio (Sp K) (1 : Fin 2) 0) :=
  congrArg ((axisMap h).hom.appLE _ _ (preimage_axisChart h).ge) axisChartEquiv_X

private theorem finite_injective_appLE {X Y : Scheme.{0}} (p : X ⟶ Y)
    [IsFinite p] [Surjective p] [AlgebraicGeometry.IsReduced Y]
    {U : Y.Opens} {V : X.Opens} (hu : IsAffineOpen U) (e : p ⁻¹ᵁ U = V) :
    (p.appLE U V e.ge).hom.Finite ∧ Function.Injective (p.appLE U V e.ge).hom := by
  subst V
  rw [Scheme.Hom.appLE_eq_app]
  have := IsSchemeTheoreticallyDominant.of_isDominant p
  exact ⟨p.finite_app U hu, p.app_injective U⟩

/-- The finite free algebra on the affine chart of the projection. -/
theorem axisChart_finite_free [Smooth C.π] [IsProjective C.π] [IrreducibleSpace C.X]
    (hd : ∀ z, C.π.rdim z = 1) (hn : 0 < n) :
    letI := (axisAlgebraMap h).toAlgebra
    IsAffineOpen (J.axisOpen c) ∧ Nonempty (J.axisOpen c) ∧ IsDomain (J.axisRing c) ∧
      Function.Injective (axisAlgebraMap h) ∧ Module.Finite (Polynomial K) (J.axisRing c) ∧
      Module.Free (Polynomial K) (J.axisRing c) := by
  let := (axisAlgebraMap h).toAlgebra
  let f := prod.lift C.π h.hom
  have : IsFinite f := axisMap_finite h hn
  have : Surjective f := axisMap_surjective h hd hn
  have : AlgebraicGeometry.IsIntegral (Sp K ⨯ PSpace (Fin 2)) :=
    (prod.fst : Sp K ⨯ PSpace (Fin 2) ⟶ Sp K).isIntegral_of_smooth
  have := C.π.isIntegral_of_smooth
  have hu := PSpace.isAffineOpen_relChart (Sp K) (1 : Fin 2)
  have e : f ⁻¹ᵁ PSpace.relChart (Sp K) (1 : Fin 2) = J.axisOpen c := preimage_axisChart h
  have hv : IsAffineOpen (J.axisOpen c) := by
    rw [← e]
    exact hu.preimage f
  have hv' : Nonempty (J.axisOpen c) := by
    obtain ⟨y, hy⟩ := (PSpace.isIrreducible_relChart (Sp K) (1 : Fin 2)).1
    obtain ⟨x, rfl⟩ := f.surjective y
    rw [← e]
    exact ⟨⟨x, hy⟩⟩
  have hdom : IsDomain (J.axisRing c) := inferInstance
  obtain ⟨hfin, hinj⟩ := finite_injective_appLE f hu e
  have hi : Function.Injective (axisAlgebraMap h) := hinj.comp (axisChartEquiv K).injective
  have hfinite : Module.Finite (Polynomial K) (J.axisRing c) :=
    hfin.comp (axisChartEquiv K).finite
  have : Module.IsTorsionFree (Polynomial K) (J.axisRing c) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr hi
  exact ⟨hv, hv', hdom, hi, hfinite, inferInstance⟩

end JoiningSection

namespace PointedModel

open JoiningSection

/-- The chart of the same pointed model on which the pencil was chosen. -/
theorem axisChart_finite_free {X : SchFT K} {p q : X.ratPt} (M : PointedModel X p q n)
    [Fintype M.sectionJ.ι] (σ : K →+* ℂ) [PathConnectedSpace (X.pt (Sp.pt σ))]
    {c d : (Fin n → M.sectionJ.ι) → K}
    (h : (M.sectionJ.L ^ n).Generates (M.sectionJ.axisPair c d)) (hn : 0 < n) :
    letI := (axisAlgebraMap h).toAlgebra
    Surjective (axisMap h).hom ∧ IsAffineOpen (M.sectionJ.axisOpen c) ∧
      Nonempty (M.sectionJ.axisOpen c) ∧ IsDomain (M.sectionJ.axisRing c) ∧
      Function.Injective (axisAlgebraMap h) ∧
      Module.Finite (Polynomial K) (M.sectionJ.axisRing c) ∧
      Module.Free (Polynomial K) (M.sectionJ.axisRing c) := by
  have := M.irreducible σ
  exact ⟨axisMap_surjective h M.dim hn, JoiningSection.axisChart_finite_free h M.dim hn⟩

end PointedModel
end SectionConjecture.LogBound.PlaneAnchor
