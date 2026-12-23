import SectionConjecture.LogBound.ValuedOutput.Family
import SectionConjecture.LogBound.Output.Price

/-!
# The finite-place signed identity for a family of stacks

Equation (22.2) `eq:tworows` before passing from the independent
images to one present subquotient. The weight is the same as for the
complex place. Only the difference must have a real limit.
-/

open Matrix

namespace SectionConjecture.LogBound.ValuedOutput

noncomputable section

open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation Scored
open PadicSchanuel.LocalWeights PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
open scoped Classical

open Pivot Stack Stack.Window Schanuel.Pairing

variable [HasFullValueGroup]

open Output (pair direct onto)
open Output.Family (weight)

variable {ι α : Type} {W : ValuedEnvironment ι} {R : Reg ι} {u v : Term α}

open OAI.Analysis ShiftedLattice Filter Topology

namespace Family

variable (S : Family W R u v)
variable (L : ∀ i, Bool → (Matrix (R i) (R i) ℂ)ˣ) (Z : ∀ i, Matrix (R i) (R i) ℂ)

/-- The varying normalized tensor prices for the positive sign. -/
def plus (i : ι) : ℝ := ((S.T i).tensorₚ (L i) (Z i)).gen.volₚ (W.bell i)

/-- The negative price uses the fixed internal tensor only. -/
def minus (i : ι) : ℝ := (S.T i).internalₚ.gen.volₚ (W.bell i)

variable [ValuedLatticeLaws]

/-- The direct image of the two nested terms and the two independent
baselines, expressed by lattice operations in [S]. -/
theorem formula :
    (S.independent L Z).lat =
    (((S.series.nested u).lat.sum (S.series.nested v).lat).sum
      ((S.base false).lat.sum (S.base true).lat)).push (pair R).toFrame
        (fun i => direct (S.T i) (L i) (Z i)) (fun i => onto (S.T i) (L i) (Z i)) := by
  unfold independent
  rw [ValuedPresentation.push_lat, ValuedPresentation.sum_lat,
    ValuedPresentation.sum_lat, ValuedPresentation.sum_lat]

/-- The identity in the ordered real germ. Trimming is used only on
linear operations with fixed real coefficients. -/
theorem price (p : ℝ) :
    algebraMap ℝ (RealGerm W.U) (2 * p) *
      (vol (S.independent L Z).lat - vol (S.independent L 0).lat) =
    algebraMap ℝ (RealGerm W.U) (weight u v p) *
      (trim W.U (S.plus L Z) - trim W.U S.minus) := by
  rw [← S.lattice, ← S.lattice, vol_floor_latₚ, vol_floor_latₚ, ← trim_sub, ← trim_sub,
    ← trim_const_mul, ← trim_const_mul]
  exact trim_congr (.of_forall fun i => (S.T i).priceₚ (L i) (Z i) (W.bell i) p)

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

end Family

end
end SectionConjecture.LogBound.ValuedOutput
