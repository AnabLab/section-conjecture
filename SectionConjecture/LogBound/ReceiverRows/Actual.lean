import SectionConjecture.LogBound.ReceiverRows.Row

/-!
# The receiver row at an ordinary tuple

Section 23.8, the actual receiver at the selected units, and
Corollary 23.5 (`cor:orduse`). The receiver volume of the test at
an ordinary tuple of units, evaluated in the lifted field, is the
hub limit of the row at the corresponding point of the common
torus. The lift of a local price agrees with it on vectors from the
local field (`LocalPriceExtension.eq`). The embedding of the local
field is an isometry. So it commutes with the totalized Laurent
sums.

Together with `vol_eq` this gives both sides of a matched row in
`Signed.Matched`: the generic value is the best limit, the value
at the selected tuple is the limit there.
-/

open Filter Topology

namespace SectionConjecture.LogBound.ReceiverRows

noncomputable section

open OAI.NumberTheory.Transcendence
open Schanuel.Presentation Schanuel.ThermalPrice PeriodBounds Tensor
open VolumeComparison VolumeComparison.GaussNorm VolumeComparison.PriceSelection
open VolumeComparison.Puiseux PadicSchanuel.LocalWeights
open Hubs UnitGrid

variable {p N : ℕ} [Fact p.Prime] [HasFullValueGroup]
  {M : PortLayout} {Y : Finset ℝ} {Q C J K : Type}
  [Field K] [Fintype Q] [Fintype C] [Nonempty C] [Fintype J]

/-- The embedding of the local field into the lifted field is an
isometry. -/
theorem glaze_isometry (L : LocalPriceExtension p) : Isometry (glaze L) :=
  (AddMonoidHomClass.isometry_iff_norm (glaze L)).mpr (norm_glaze L)

/-- Evaluation commutes with the embedding, also for divergent
series, whose totalized values are zero on both sides. -/
theorem eval_glaze (L : LocalPriceExtension p) (σ : K →+* ℂ_[p]) (y : J → ℂ_[p])
    (F : Puiseux J K) :
    eval ((glaze L).comp σ) (glaze L ∘ y) F = glaze L (eval σ y F) := by
  have ht (n : J → ℤ) : term ((glaze L).comp σ) (glaze L ∘ y) F n =
      glaze L (term σ y F n) := by
    simp only [term, mon, RingHom.comp_apply, Function.comp_apply, map_mul, map_prod,
      map_zpow₀]
  simp only [eval, ht]
  exact ((glaze_isometry L).isClosedEmbedding.map_tsum (fun n => term σ y F n)).symm

variable (T : VolumeComparison.Test M Y Q C J K) (y : Y) (σ : K →+* ℂ_[p]) (w : C → ℂ_[p])
  (x : J → ℂ_[p]) (wind : J → ℕ) (slot : J → Fin N)

omit [Fintype Q] in
/-- The matrix of the test at the embedded ordinary tuple is the
embedded panel. -/
theorem run_glaze (box : DenseValueField) (L : LocalPriceExtension p) (z : Torus p N) :
    vec (T.run (Port.frozen box L σ fun j => glaze L (x j * restrict slot z j ^ wind j))
      (L.ι ∘ w)) =
      L.ι ∘ panel T y σ w (fun j => x j * restrict slot z j ^ wind j) := by
  funext a
  rw [Matched.entry T y, Port.evalM_apply]
  change L.ι (w (a.2.1 y)) * (WithAbs.equiv _) (eval ((glaze L).comp σ)
      (glaze L ∘ fun j => x j * restrict slot z j ^ wind j) (vec (stitch M Y T.block) a)) =
    L.ι (w (a.2.1 y) * eval σ (fun j => x j * restrict slot z j ^ wind j)
      (vec (stitch M Y T.block) a))
  rw [eval_glaze, map_mul]
  rfl

variable [Nonempty Q] {θ : ℝ} (hw : ∀ c, w c ≠ 0) (P : NonarchimedeanPrice ℂ_[p] θ)

/-- **The actual receiver at a tuple.** The receiver volume at the
embedded ordinary tuple equals the hub limit of the row at the
corresponding point of the common torus. -/
theorem vol_actual (box : DenseValueField) (L : LocalPriceExtension p) (z : Torus p N) :
    T.vol (Port.frozen box L σ fun j => glaze L (x j * restrict slot z j ^ wind j))
        (L.ι ∘ w) (L.up P) =
      (row T y σ w x wind slot hw P).limit z := by
  unfold Test.vol Row.limit
  congr 1
  funext h
  simp only [Test.fee, water, splash, add_zero, ValuationType.cost, PortLayout.scene,
    dite_eq_left (inferInstance : Nonempty (Q × M.port)), run_glaze T y σ w x wind slot,
    L.eq, row_value]

end
end SectionConjecture.LogBound.ReceiverRows
