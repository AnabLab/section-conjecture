import SectionConjecture.LogBound.TorusCovariance.Read
import OAI.NumberTheory.Transcendence.PadicSchanuel.FourierFrames.BranchCovariance

/-!
# The small-argument condition on the original coordinates

Section `sec:last5`. Separate the choice of branch from the
inequalities on the actual torus variables.
-/

namespace SectionConjecture.LogBound.TorusCovariance

noncomputable section

open OAI.LinearAlgebra.Matrix (permuteJets)
open OAI.Analysis.Fourier OAI.NumberTheory.Transcendence.PadicSchanuel
open Polylogarithm FourierFrames Matrix
open Equiv (Perm)
open PowerSeries

variable {s : Shape} {n : ℕ} [NeZero n]
  {m : Type} [Fintype m] [DecidableEq m]
  (p : GL s.Wire (ZMod n) →* Perm m)

open TorusActions
open OAI.NumberTheory.Transcendence.PolyAction

variable (v : AbsoluteValue ℂ ℝ)
  (c : s.Code) (i : s.Q) {y : s.Q → ℂˣ} (a : Endpoint n y)

/-- Smallness is tested on the torus variables, without
choosing a branch of any coordinate root first. -/
def Small (y : s.Q → ℂˣ) : Prop :=
  ∀ u ∈ s.active c i, v (monoEval u (fun j => (y j).val)) < 1

/-- Smallness descends to the active monomial in all marked roots. -/
theorem small_roots (h : Small v c i y) (u : s.Q →₀ ℕ) (hu : u ∈ s.active c i) :
    v (monoEval u (fun j => (a.r j).val)) < 1 := by
  apply (pow_lt_one_iff_of_nonneg (v.nonneg _) (NeZero.ne n)).mp
  rw [← map_pow]
  have he : monoEval u (fun j => (a.r j).val) ^ n =
      monoEval u (fun j => (y j).val) := by
    rw [monoEval_prod, monoEval_prod, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [pow_right_comm, ← Units.val_pow_eq_pow_val, a.power]
  rw [he]
  exact h u hu

/-- Use principal branches for the sheet roots while retaining
the original marking on all coordinates. -/
def actual : EndpointRoots s c i n :=
  endpointFamily c i n v a.ζ.val (fun j => (a.r j).val)

/-- On the prescribed small arguments these branches have all
the compatibility properties used by the pinned result. -/
theorem settled (hv : Radicals.Tame n v) (h : Small v c i y) :
    (actual v c i a).Settled v a.ζ.val :=
  endpointRoots_compatible (IsPrimitiveRoot.coe_units_iff.mpr a.primitive)
    hv (fun j => (a.r j).ne_zero) (small_roots v c i a h)

end
end SectionConjecture.LogBound.TorusCovariance
