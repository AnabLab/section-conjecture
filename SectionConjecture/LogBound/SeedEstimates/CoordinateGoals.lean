import SectionConjecture.LogBound.SeedEstimates.GeometricTree

/-!
# Coordinates of flags in the geometric tree

These identities transport the three internal operations of `Plan` through the chosen
index equivalences before specialization (`trmark.tex`, lines 7–18).
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid Transport OrdinaryTree MatrixApprox
open scoped LaurentSeries

variable {K i j I J : Type} [Field K]
    [Fintype i] [DecidableEq i] [Fintype j] [DecidableEq j]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (e : i ≃ I) (q : j ≃ J)

omit [DecidableEq i] [Fintype I] [DecidableEq I] in
private theorem mem_coordinates {e : i ≃ I} {F : ModuleFlag K i} {k : ℤ} {v : I → K} :
    v ∈ F.map (basisMap K e) k ↔ v ∘ e ∈ F k := by
  rw [ModuleFlag.mem_map]
  simp only [basisMap_mulVec_equiv]
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa [Function.comp_assoc] using hx
  · exact fun h => ⟨_, h, by ext; simp⟩

/-- The ordered sum uses the sum of the two coordinate equivalences. -/
theorem coordinates_plus (F : ModuleFlag K i) (G : ModuleFlag K j) :
  (F.map (basisMap K e)).plus (G.map (basisMap K q)) =
    (F.plus G).map (basisMap K (e.sumCongr q)) := by
  ext k v
  rw [ModuleFlag.mem_plus, mem_coordinates, mem_coordinates, mem_coordinates, ModuleFlag.mem_plus]
  rfl

/-- Taking the image of a flag commutes with reindexing the arrow. -/
theorem coordinates_map (F : ModuleFlag K i) (g : Matrix J I K) :
  (F.map (basisMap K e)).map g =
    (F.map (g.submatrix q e)).map (basisMap K q) := by
  rw [← ModuleFlag.map_mul_mat, ← ModuleFlag.map_mul_mat, mul_basisMap, basisMap_mul]
  congr 1
  ext
  simp

/-- Taking the inverse image of a flag commutes with reindexing the arrow. -/
theorem coordinates_comap (G : ModuleFlag K j) (g : Matrix J I K) :
  (G.map (basisMap K q)).comap g =
    (G.comap (g.submatrix q e)).map (basisMap K e) := by
  ext k v
  rw [ModuleFlag.mem_comap, mem_coordinates, mem_coordinates, ModuleFlag.mem_comap,
    submatrix_mulVec_equiv]
  simp [Function.comp_assoc]

end

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
