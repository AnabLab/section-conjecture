import SectionConjecture.LogBound.SeedEstimates.PlanGraph
import SectionConjecture.LogBound.SeedEstimates.GraphReadings

/-!
# The issued numerator at an observed arrow

Trmark 298–318. Use the denominator fixed by the ordinary Betti
matrix in both measurements, including the ordered reindexing.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink Availability
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds
open Nonstandard Grid

variable {R : Type} {i j : FI} [M : World] [Arith M] [BandRules M]
    {I J : Type} [FrameIx I] [FrameIx J] [Fintype I] [Fintype J]

/-- A single integral matrix serves in the lattice calculation and
the map on finite labels. The premise is the Betti part of Stage.sameArrow. -/
theorem Arrow.numer_at (f : Arrow R i j) (e : i.α ≃ I) (q : j.α ≃ J)
    {r : Matrix J I ℚ} (same : r.submatrix q e = f.betti) (K : Band) :
    let Z := (f.cleared.val.submatrix q.symm e.symm).map (Int.castRingHom (★ℤ))
    ∃ F, Numer (r.map (Rat.castHom (★ℚ_[2]))) F ∧ K.pMap F = K.zMap Z := by
  intro Z
  refine ⟨Z.map (algebraMap (★ℤ) (★ℤ_[2])), ?_, Band.pMap_int K Z⟩
  obtain ⟨n, hn, h⟩ := f.cleared.property
  refine ⟨n, hn, ?_⟩
  ext y x
  obtain ⟨s, rfl⟩ := q.surjective y
  obtain ⟨t, rfl⟩ := e.surjective x
  have eq := congrArg (Rat.castHom (★ℚ_[2])) (congrFun (congrFun h s) t)
  simp only [Z, Matrix.map_apply, submatrix_apply, q.symm_apply_apply, e.symm_apply_apply,
    Int.coe_castRingHom, Rat.coe_castHom, Matrix.smul_apply, map_intCast, map_nsmul] at eq ⊢
  rw [show r (q s) (e t) = f.betti s t from congrFun (congrFun same s) t]
  exact eq

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
