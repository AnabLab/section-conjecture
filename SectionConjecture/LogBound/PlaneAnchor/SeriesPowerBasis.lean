import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Identifying the monic algebra of the formal pole chart

Let `G` be a monic polynomial over `A⟦X⟧` with reduction `f` at `X = 0`, and let `B` be
`AdjoinRoot f`. A root `z` of `G` in `B⟦X⟧` that reduces to the universal root of `f` induces an
isomorphism from `AdjoinRoot G` to `B⟦X⟧`. This is C2.3 of the plan on issue #2721.

The proof compares the power basis of `AdjoinRoot G` with a given constant power basis of `B⟦X⟧`:
the matrix of the induced map reduces to the identity at `X = 0`, so its determinant is a unit.
No splitting of `f` and no hypothesis on the commutative ring `A` is needed. -/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Adjoint

open scoped PowerSeries

namespace SeriesPowerBasis

/-- A monic polynomial over power series has the same degree as its reduction, also over the
zero ring. -/
theorem natDegree_eq {A : Type} [CommRing A] {f : Polynomial A} {G : Polynomial A⟦X⟧}
    (hg : G.Monic) (h0 : G.map PowerSeries.constantCoeff = f) :
    G.natDegree = f.natDegree := by
  cases subsingleton_or_nontrivial A
  · rw [Subsingleton.elim G 0, Subsingleton.elim f 0, Polynomial.natDegree_zero,
      Polynomial.natDegree_zero]
  · rw [← h0, hg.natDegree_map]

/-- The action of a power series on a series of an algebra reduces to the action of its
constant coefficient. -/
theorem constantCoeff_smul {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    (c : A⟦X⟧) (x : B⟦X⟧) :
    PowerSeries.constantCoeff (c • x) =
      PowerSeries.constantCoeff c • PowerSeries.constantCoeff x := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, PowerSeries.algebraMap_apply'',
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]

/-- In a constant power basis, the matrix of the powers of a lift of the universal root
reduces to the identity. -/
theorem map_toMatrix_pow {A : Type} [CommRing A] {f : Polynomial A} (hf : f.Monic)
    (b : Module.Basis (Fin f.natDegree) A⟦X⟧ (AdjoinRoot f)⟦X⟧)
    (hb : ∀ i, b i = PowerSeries.C (AdjoinRoot.root f ^ i.val))
    (z : (AdjoinRoot f)⟦X⟧) (hz : PowerSeries.constantCoeff z = AdjoinRoot.root f) :
    (b.toMatrix fun j : Fin f.natDegree ↦ z ^ j.val).map PowerSeries.constantCoeff = 1 := by
  let p : Module.Basis (Fin f.natDegree) A (AdjoinRoot f) := (AdjoinRoot.powerBasis' hf).basis
  have hp (i : Fin f.natDegree) : p i = AdjoinRoot.root f ^ i.val :=
    (AdjoinRoot.powerBasis' hf).basis_eq_pow i
  ext i j
  have h := congrArg PowerSeries.constantCoeff (b.sum_repr (z ^ j.val))
  simp only [map_sum, constantCoeff_smul, hb, PowerSeries.constantCoeff_C, map_pow, hz, ← hp] at h
  have h' := congrArg (fun x ↦ p.repr x i) h
  simp only [p.repr_sum_self, p.repr_self] at h'
  rw [Matrix.map_apply, Module.Basis.toMatrix_apply, h', Matrix.one_apply, Finsupp.single_apply]
  simp only [eq_comm]

end SeriesPowerBasis

/-- The formal root gives coordinates over the whole base, including
when the fibre has no rational choice of a single pole. -/
theorem series_power_basis {A : Type} [CommRing A] {f : Polynomial A}
    {G : Polynomial A⟦X⟧} (hf : f.Monic) (hg : G.Monic)
    (h0 : G.map PowerSeries.constantCoeff = f)
    (b : Module.Basis (Fin f.natDegree) A⟦X⟧ (AdjoinRoot f)⟦X⟧)
    (hb : ∀ i, b i = PowerSeries.C (AdjoinRoot.root f ^ i.val))
    (z : (AdjoinRoot f)⟦X⟧) (hz : PowerSeries.constantCoeff z = AdjoinRoot.root f)
    (he : Polynomial.aeval z G = 0) :
    ∃ e : AdjoinRoot G ≃ₐ[A⟦X⟧] (AdjoinRoot f)⟦X⟧, e (AdjoinRoot.root G) = z := by
  let φ : AdjoinRoot G →ₐ[A⟦X⟧] (AdjoinRoot f)⟦X⟧ :=
    AdjoinRoot.liftAlgHom G (Algebra.ofId _ _) z he
  have hφ : φ (AdjoinRoot.root G) = z := AdjoinRoot.liftAlgHom_root ..
  let q : Module.Basis (Fin f.natDegree) A⟦X⟧ (AdjoinRoot G) :=
    (AdjoinRoot.powerBasis' hg).basis.reindex
      (finCongr (SeriesPowerBasis.natDegree_eq hg h0))
  have hq (j : Fin f.natDegree) : q j = AdjoinRoot.root G ^ j.val := by
    rw [Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]
    rfl
  have hm : LinearMap.toMatrix q b φ.toLinearMap =
      b.toMatrix fun j : Fin f.natDegree ↦ z ^ j.val := by
    ext i j
    rw [LinearMap.toMatrix_apply, Module.Basis.toMatrix_apply, hq, AlgHom.toLinearMap_apply,
      map_pow, hφ]
  have hdet : IsUnit (LinearMap.toMatrix q b φ.toLinearMap).det := by
    rw [hm, PowerSeries.isUnit_iff_constantCoeff, RingHom.map_det, RingHom.mapMatrix_apply,
      SeriesPowerBasis.map_toMatrix_pow hf b hb z hz, Matrix.det_one]
    exact isUnit_one
  exact ⟨AlgEquiv.ofBijective φ (LinearEquiv.ofIsUnitDet hdet).bijective, hφ⟩

end SectionConjecture.LogBound.PlaneAnchor.Adjoint
