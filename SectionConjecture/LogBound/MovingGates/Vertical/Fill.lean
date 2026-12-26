import SectionConjecture.LogBound.MovingGates.Vertical.Mesh
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights.DoubleProof
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.LoopAccuracy

/-!
# Completion of the arithmetic mesh

For trcal 289–312 and Proof-SeedSquare §4, complete the mesh before
forming its signal. The extra entries are doubled ideal permutations
over the series ring. They have determinant one, require no fresh
steps and leave every sampled arithmetic gate unchanged.
-/

namespace SectionConjecture.LogBound.MovingGates.Vertical

noncomputable section

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink.Transport
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds CompositeHeights
open ShearCalibration AnnularComparison Rect DiagramBounds VolumeComparison Puiseux
open OAI.NumberTheory.Transcendence.Schanuel Presentation Circuit
open Adapter Matrix Equiv Filter MarkedSystems MarkedCharts
open scoped Alphabet Classical
open scoped OAI.AlgebraicGeometry.ZilberPink.Grid

private theorem det_bidir {R X Y : Type} [CommRing R] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (p : Perm (X × Y)) :
    ((Jet.bidir p).pmat R).det = 1 := by
  have double_eq : (double (p.pmat R) ((p⁻¹).pmat R)).val = (Jet.bidir p).pmat R := by
    have lr : p.pmat R * (p⁻¹).pmat R = 1 := pmat_mul_symm p
    have rl : (p⁻¹).pmat R * p.pmat R = 1 := pmat_symm_mul p
    rw [double_exact _ _ lr rl]
    ext ⟨x, b, y⟩ ⟨x', b', y'⟩
    cases b <;> cases b' <;> simp [CompositeHeights.stack, pmat_apply', Jet.bidir, Prod.ext_iff]
  rw [← double_eq, det_double]

variable {L : TensorBand} {p : Pool} {o : Extras} {b : ℕ}
  (k η : ℝ) (A : Matrix L.n L.n ℤ) (v : MeshData p o b L)

private theorem ideal_routes (l : ℕ → ℕ) (i d : ℕ) :
    p.ShearRoutes o b d (pm (Puiseux Bool qbar)
      (pageSector l (Fin d) (PeriodCalibration.pocket L A) i)) := by
  refine ⟨⟨Knot.perm _, ?_⟩, ?_⟩
  · rw [← map_inv]
    exact Knot.perm _
  · rw [pm_val, show pageSector l (Fin d) (PeriodCalibration.pocket L A) i =
        Jet.bidir (Transit.stamp L l i d (PeriodCalibration.pocket L A false))
        from pageSector_eq_bidir (l := l i) (PeriodCalibration.pocket_flip L A)]
    exact det_bidir _

/-- Fill unused entries by the ideal shear without changing the pool,
the coefficient data or the allowed depth of the recipe. -/
def completeMesh : MeshData p o b L where
  g l i d := if selected k η l i d then v.g l i d else
    pm (Puiseux Bool qbar) (pageSector l (Fin d) (PeriodCalibration.pocket L A) i)
  chord l i d := by
    split
    · exact v.chord l i d
    · exact ideal_routes A l i d

/-- The arithmetic gates coincide at every sampled entry. -/
theorem completeMesh_g (n i : ℕ) :
    (completeMesh k η A v).g (TensorBand.span n) i (TensorBand.tone k η n i) =
      v.g (TensorBand.span n) i (TensorBand.tone k η n i) :=
  ite_eq_left ⟨n, rfl, rfl⟩

/-- The equality persists after descent to the coefficient field. -/
theorem completeMesh_fleet {K : Type} [Field K] (φ : K →+* qbar) (n : ℕ) :
    (completeMesh k η A v).fleet φ k η n = v.fleet φ k η n := by
  funext i
  simp only [MeshData.fleet, completeMesh_g]

private theorem eval_permutation {X : Type} [Fintype X] [DecidableEq X]
    (σ : qbar →+* ℂ) (z : Bool → ℂ) (π : Perm X) :
    evalM σ z (pm (Puiseux Bool qbar) π).val = (pm ℂ π).val := by
  rw [pm_val, pm_val, ← π.pmat_map (HahnSeries.C : qbar →+* Puiseux Bool qbar),
    ← π.pmat_map σ]
  ext i j
  exact Puiseux.eval_C (σ := σ) (z := z) _

/-- Evaluation of the full mesh commutes with completion. This is
equality of signals on the whole torus before taking any limit. -/
theorem completeMesh_signalAt (σ : qbar →+* ℂ) (R : Bool → ℝ) :
    (completeMesh k η A v).signalAt σ R =
      complete k η (PeriodCalibration.pocket L A) (v.signalAt σ R) := by
  funext θ l i d
  by_cases h : selected k η l i d
  · simp only [MeshData.signalAt, completeMesh, complete, ite_eq_left h]
  · simp only [MeshData.signalAt, completeMesh, complete, ite_eq_right h, eval_permutation]

/-- The arithmetic completion gives uniform slices of the mesh's own signal.
In particular, one can take this mesh when applying the vertical comparison
without imposing any condition on entries outside the sample. -/
theorem uniform_of_completed_mesh : ∀ᶠ C₁ : ℕ in atTop,
    ∀ {S : Bottom} {L : TensorBand} (k η : ℝ) {p : Pool} {o : Extras} {b : ℕ}
      (v : MeshData p o b L) (P : MarkedChart S) (a : Circle → S.A →+* ℂ)
      (σ : qbar →+* ℂ) (A : Matrix L.n L.n ℤ) (r : ℕ) (_ : A.det ≠ 0)
      (_ : ∀ i j, (A i j).natAbs ≤ r) (R : Bool → ℝ) (_ : 4 * Real.exp (-R false) ≤ 1)
      (_ : ∀ x, Tuning S.m P.q σ (horizontal R x) (a x))
      (_ : ∀ x, ∀ i ∈ S.C.holes, a x i = a x S.c ∨
        4 * Real.exp (-R false) ≤ ‖a x i - a x S.c‖)
      (_ : ∀ x, ∀ i ∈ S.C.holes, 4 * Real.exp (-R false) ≤ ‖a x i - a x S.c - 1‖)
      (_ : ∀ x, ∃ (F : Patches P (a x)) (N : ℕ), ∀ n i,
        let l := TensorBand.span n
        let d := TensorBand.tone k η n i
        SeriesPage F N p R x σ C₁ (L.row l i) d
          (Transit.stamp L l i d (PeriodCalibration.pocket L A false)) (v.g l i d).val),
    Transit.UniformSlices S.C.holes.card (100 * C₁) r R
      ((completeMesh k η A v).signalAt σ R) := by
  filter_upwards [uniform_of_mesh] with C₁ h
  intro S L k η p o b v P a σ A r hdet hsize R hs ha hc hu hpage
  rw [completeMesh_signalAt]
  exact h k η v P a σ A r hdet hsize R hs ha hc hu hpage

end
end SectionConjecture.LogBound.MovingGates.Vertical
