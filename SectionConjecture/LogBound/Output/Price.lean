import SectionConjecture.LogBound.Output.Family

/-!
# The exact normalized difference of the two hub prices

Lemma 22.2 (`lem:pivot`), (22.2) (`eq:tworows`). Compare the scored
programs with the independently constructed geometric image in [S].
-/

open Matrix

namespace SectionConjecture.LogBound.Output

noncomputable section

open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation Scored
open scoped Classical

open Pivot Stack Stack.Window Schanuel.Pairing

variable {ι α : Type} {W : Env ι} {R : Reg ι} {u v : Term α}

open OAI.Analysis ShiftedLattice Filter Topology

namespace Family

variable (S : Family W R u v)
variable (L : ∀ i, Bool → (Matrix (R i) (R i) ℂ)ˣ) (Z : ∀ i, Matrix (R i) (R i) ℂ)

/-- The varying normalized tensor prices for the positive sign. -/
def plus (i : ι) : ℝ := ((S.T i).tensor (L i) (Z i)).gen.vol (W.bell i)

/-- The negative price uses the fixed internal tensor only. -/
def minus (i : ι) : ℝ := (S.T i).internal.gen.vol (W.bell i)

/-- Number of stacked row blocks times the number of windows. -/
def weight (u v : Term α) (p : ℝ) : ℝ :=
  Fintype.card (Rows (Branch.compile u) (Branch.compile v)) * p

variable [Presentation.Sound]

/-- The direct image of the two nested terms and the two independent
baselines, expressed by lattice operations in [S]. -/
theorem formula :
    (S.independent L Z).lat =
    (((S.series.nested u).lat.sum (S.series.nested v).lat).sum
      ((S.base false).lat.sum (S.base true).lat)).push (pair R).toFrame
        (fun i => direct (S.T i) (L i) (Z i)) (fun i => onto (S.T i) (L i) (Z i)) := by
  unfold independent
  rw [Rep.push_lat, Rep.sum_lat, Rep.sum_lat, Rep.sum_lat]

/-- The identity in the ordered real germ. Trimming is used only on
linear operations with fixed real coefficients. -/
theorem price (p : ℝ) :
    algebraMap ℝ (RealGerm W.U) (2 * p) *
      (vol (S.independent L Z).lat - vol (S.independent L 0).lat) =
    algebraMap ℝ (RealGerm W.U) (weight u v p) *
      (trim W.U (S.plus L Z) - trim W.U S.minus) := by
  rw [← S.lattice, ← S.lattice, vol_floor_lat, vol_floor_lat, ← trim_sub, ← trim_sub,
    ← trim_const_mul, ← trim_const_mul]
  exact trim_congr (.of_forall fun i => (S.T i).price (L i) (Z i) (W.bell i) p)

/-- Interpret the germ equality as a real limit for the weighted
difference. This does not require separate bounds on the two signs. -/
theorem tendsto (p r : ℝ)
    (h : algebraMap ℝ (RealGerm W.U) (2 * p) *
      (vol (S.independent L Z).lat - vol (S.independent L 0).lat) =
        algebraMap ℝ (RealGerm W.U) r) :
    Tendsto (fun i => weight u v p * (S.plus L Z i - S.minus i)) W.U (𝓝 r) := by
  rw [← trim_tendsto_iff, trim_const_mul, trim_sub, ← price]
  exact h

/-- For separately convergent prices recover the factor multiplying
the difference of the real limits. -/
theorem limits (p : ℝ) {a b : ℝ}
    (ha : Tendsto (S.plus L Z) W.U (𝓝 a)) (hb : Tendsto S.minus W.U (𝓝 b)) :
    algebraMap ℝ (RealGerm W.U) (2 * p) *
      (vol (S.independent L Z).lat - vol (S.independent L 0).lat) =
    algebraMap ℝ (RealGerm W.U) (weight u v p * (a - b)) := by
  rw [S.price, trim_tendsto_iff.mpr ha, trim_tendsto_iff.mpr hb, map_mul, map_sub]

/-- For cell-valued geometric outputs, the same identity holds over ℝ.
The cell witnesses occur only in order to read their real volumes. -/
theorem cell (p : ℝ) {a b : ℝ}
    (ha : Tendsto (S.plus L Z) W.U (𝓝 a)) (hb : Tendsto S.minus W.U (𝓝 b))
    (x y : Cell W ((pair R).post W.thermalScale)) (hx : x.val = (S.independent L Z).lat)
    (hy : y.val = (S.independent L 0).lat) :
    2 * p * (vol x - vol y) = weight u v p * (a - b) := by
  apply (algebraMap ℝ (RealGerm W.U)).injective
  rw [map_mul, map_sub, ← liftH_ht W.U (vol x), ← liftH_ht W.U (vol y),
    x.liftH_vol, y.liftH_vol, hx, hy]
  exact S.limits L Z p ha hb

end Family

end
end SectionConjecture.LogBound.Output
