import SectionConjecture.LogBound.Flags.Endpoints
import SectionConjecture.LogBound.PhaseTests.Replica

/-!
# Changing both operands in the local metrics

Lemma 22.1 (`lem:compile5`), (21.4) (`eq:mean5`) and §23.7.
Work with a metric at each entry and compare the two endpoints
separately in root mean square. The geometric step uses two
entries of the same batch at the selected private phase.
-/

namespace SectionConjecture.LogBound.Volume

noncomputable section

open Flags

variable {n : ℕ} {σ : ℝ}

variable {X : Fin n → Type*} [∀ i, PseudoMetricSpace (X i)]
  {x y x' y' : ∀ i, X i} {R : ℝ}

/-- The four-point estimate in signal units, averaged only after
both operands have been put in the same order. -/
theorem endpoints (hR : 0 < R)
    (hx : rms (fun i => dist (x i) (x' i) / R) ≤ σ)
    (hy : rms (fun i => dist (y i) (y' i) / R) ≤ σ) :
    Endpoints (fun i => dist (x i) (y i) / R) (fun i => dist (x' i) (y' i) / R) σ := by
  refine ⟨_, _, ?_, hx, hy⟩
  intro i
  rw [← sub_div, abs_div, abs_of_pos hR, ← add_div]
  exact div_le_div_of_nonneg_right (abs_sub_le_iff.mpr
    ⟨sub_le_iff_le_add.mpr (dist_triangle4_right ..),
      sub_le_iff_le_add'.mpr (dist_triangle4_left ..)⟩) hR.le

open PhaseTests

/-- Recover both endpoint bounds at one phase. The two arrays
can have different partitions into rows, and can be reindexed
independently before the distances are formed. -/
theorem phase_endpoints {d : ℕ} {B : Batch d} {w : UnitAddTorus (Fin d)}
    (good : B.Good w) (hR : 0 < R) (a b : Fin B.size)
    (ha : B.allowance a ≤ σ) (hb : B.allowance b ≤ σ)
    (ea : Fin n ≃ Fin (B.n a)) (eb : Fin n ≃ Fin (B.n b))
    (hx : ∀ i, dist (x i) (x' i) / R = (B.windows a).error w (ea i))
    (hy : ∀ i, dist (y i) (y' i) / R = (B.windows b).error w (eb i)) :
    Endpoints (fun i => dist (x i) (y i) / R) (fun i => dist (x' i) (y' i) / R) σ := by
  have move (c : Fin B.size) (e : Fin n ≃ Fin (B.n c)) :
      rms (fun i => (B.windows c).error w (e i)) < B.allowance c := by
    have he : n = B.n c := by simpa using Fintype.card_congr e
    have he' : (n : ℝ) = B.n c := by exact_mod_cast he
    have hr : meanSq (fun i => (B.windows c).error w (e i)) =
        meanSq ((B.windows c).error w) := by
      unfold meanSq
      rw [he']
      exact Equiv.sum_comp e (fun i => (B.n c : ℝ)⁻¹ * (B.windows c).error w i ^ 2)
    unfold rms
    rw [hr]
    exact good c
  apply endpoints hR
  · simp_rw [hx]
    exact (move a ea).le.trans ha
  · simp_rw [hy]
    exact (move b eb).le.trans hb

end
end SectionConjecture.LogBound.Volume
