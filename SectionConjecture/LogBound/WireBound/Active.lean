import SectionConjecture.LogBound.WireBound.Calls

/-!
# Heated wires in the valued origin component

[S], Proposition `prop:cloud-templates`, and §22.1. At fixed
temperature in cloud units, a bounded scaled logarithm of the
register size suffices. No assumption about the prime factors
of the register size is needed for this part.
-/

open Matrix

namespace SectionConjecture.LogBound.WireBound

noncomputable section

open OAI.NumberTheory.Transcendence
open Tensor Tensor.Flat Schanuel Schanuel.Presentation
open PadicSchanuel.LocalWeights PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
open OAI.Analysis
open scoped Classical Kronecker

open Schanuel.ShiftedLattice Filter WireTensor

variable [HasFullValueGroup]


open Topology

variable {ι : Type} {W : ValuedEnvironment ι} {R : Reg ι}

/-- Bounded rate for the register. -/
def BoundedRate (W : ValuedEnvironment ι) (R : Reg ι) : Prop :=
  ∃ C : ℝ, ∀ᶠ i in W.U, W.eps i ^ 2 * Real.log (R.dim i) ≤ C

/-- In particular the rate limit in [S] suffices. -/
theorem bounded_of_rate {c : ℝ}
    (h : Tendsto (fun i => W.eps i ^ 2 * Real.log (R.dim i)) W.U (𝓝 c)) :
    BoundedRate W R :=
  ⟨c + 1, h.eventually_le_const (by linarith)⟩

/-- A fixed number of cloud units has mild scaled radius. -/
theorem mild (W : ValuedEnvironment ι) (a : ℝ) :
    W.Mild (fun i => |a * W.eps i| / W.eps i) := by
  simpa only [abs_mul, abs_of_pos (W.eps_pos _), mul_div_cancel_right₀ _ (W.eps_pos _).ne']
    using W.mild_const |a|

/-- The single generator of a heated wire. -/
def heated (W : ValuedEnvironment ι) (R : Reg ι) (a : ℝ) : Source W R :=
  source R (fun i => a * W.eps i) (mild W a)

variable [ValuedLatticeLaws]

/-- Membership of the actual wire in the origin component from
the bound on its squared temperature times log dimension. -/
theorem single {b : ι → ℝ} (hb : W.Mild (fun i => |b i| / W.eps i))
    {h C : ℝ} (hh : 0 < h)
    (ht : ∀ᶠ i in W.U, |b i| ≤ h ∧ b i ^ 2 * Real.log (R.dim i) ≤ C) :
    Same (originₚ W R) (source R b hb).rep.lat := by
  have hz : W.Mild (fun i => |(0 : ℝ)| / W.eps i) := by simpa using W.mild_const 0
  apply same (a := fun _ => 0) hz hb hh (C := C)
  filter_upwards [ht] with i hi
  simpa only [abs_zero, zero_sub, neg_sq] using And.intro hh.le hi

/-- The heated register at each fixed temperature in cloud units. -/
theorem active (hR : BoundedRate W R) (a : ℝ) :
    Same (originₚ W R) (heated W R a).rep.lat := by
  obtain ⟨C, hc⟩ := hR
  have ht : Tendsto (fun i => |a * W.eps i|) W.U (𝓝 0) := by
    simpa using (W.eps_zero.const_mul a).abs
  apply single (mild W a) zero_lt_one (C := a ^ 2 * C)
  filter_upwards [hc, ht.eventually_le_const zero_lt_one] with i hi hj
  refine ⟨hj, ?_⟩
  rw [mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left hi (sq_nonneg _)

end
end SectionConjecture.LogBound.WireBound
