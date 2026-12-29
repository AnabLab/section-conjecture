import SectionConjecture.LogBound.SeedEstimates.GeometricTree
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.TransportLaws

/-!
# Change of index for the formal transport

Trmark 95–111. The packet and the ordinary fuel occurrence use the
same coordinates through an equivalence. Compare the normalized
formal equations, then their Laurent flags in the ordered bases.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems FormalFlags
open scoped LaurentSeries

theorem transport_index {K I J : Type} [Field K] [CharZero K] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (e : I ≃ J)
    (W : FormalTransport K I) (V : FormalTransport K J)
    (hω : ∀ i j, V.ω (e i) (e j) = W.ω i j)
    (hG : ∀ i j, V.G (e i) (e j) = W.G i j)
    (he : ∀ i, V.e (e i) = W.e i) :
    V.F = W.F.map (MatrixApprox.basisMap K⸨X⸩ e) := by
  -- The reindexed transport solves the initial-value problem of `W.P`.
  have hω' : V.ω.submatrix e e = W.ω := Matrix.ext hω
  have hP : V.P.submatrix e e = W.P := by
    refine IVP.unique ?_ W.ode ?_
    · rw [← Matrix.submatrix_map, V.ode, ← hω', Matrix.submatrix_mul_equiv]
    · rw [← Matrix.submatrix_map, V.init, Matrix.submatrix_one_equiv, W.init]
  have hM : (V.M.map (algebraMap (PowerSeries K) K⸨X⸩)).submatrix e e =
      W.M.map (algebraMap (PowerSeries K) K⸨X⸩) := by
    rw [Matrix.submatrix_map, FormalTransport.M, FormalTransport.M, ← hP,
      ← Matrix.ext (M := V.G.submatrix e e) (N := W.G) hG, Matrix.submatrix_mul_equiv]
  -- Compare the two flags step by step, reindexing the vectors in both directions.
  funext i
  ext v
  rw [FormalTransport.F, FormalTransport.F, ModuleFlag.mem_map, mem_framed]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨_, mem_framed.mpr ⟨x ∘ e, fun j hj => hx (e j) ((he j).symm ▸ hj), rfl⟩, ?_⟩
    rw [Groups.basisMap_mulVec_equiv, ← hM, Matrix.submatrix_mulVec_equiv]
    funext j
    simp [Function.comp_def]
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨x, hx, rfl⟩ := mem_framed.mp hu
    refine ⟨x ∘ e.symm, fun j hj => hx (e.symm j) (by rwa [← he, e.apply_symm_apply]), ?_⟩
    rw [Groups.basisMap_mulVec_equiv, ← hM, Matrix.submatrix_mulVec_equiv]
    funext j
    simp [Function.comp_def]

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
