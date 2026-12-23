import SectionConjecture.LogBound.Branches.SimpleRoot
import OAI.NumberTheory.Transcendence.Shared.TateAlgebra
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-!
# Lifting the segment to an algebraic branch in the Tate algebra

Proposition 12.1. The parameter follows a line on the closed unit
disk. The estimates are uniform in the direction of that line.
-/

open OAI.NumberTheory.Transcendence.Arith.Elim
open MvPolynomial PowerSeries.Tate

namespace SectionConjecture.LogBound.Branches

noncomputable section

variable {K ι : Type} [NormedField K] [IsUltrametricDist K]

/-- The unit disk on the line from a to z. -/
abbrev Disk (K : Type) [NormedField K] [IsUltrametricDist K] := PowerSeries.Tate K 1

theorem domain (K : Type) [NormedField K] [IsUltrametricDist K] : IsDomain (Disk K) :=
  Function.Injective.isDomain forget (fun _ _ => Subtype.ext)

def line (a z : ι → K) (i : ι) : Disk K :=
  algebraMap K (Disk K) (a i) + algebraMap K (Disk K) (z i - a i) * var

theorem norm_line (a z : ι → K) (i) :
    ‖line a z i - algebraMap K (Disk K) (a i)‖ ≤ ‖z i - a i‖ := by
  rw [line, add_sub_cancel_left]
  simpa only [norm_algebraMap', norm_var, mul_one] using
    norm_mul_le (algebraMap K (Disk K) (z i - a i)) (var : Disk K)

variable [CompleteSpace K]

def start : Disk K →ₐ[K] K := eval (show ‖(0 : K)‖ ≤ 1 by simp)
def finish : Disk K →ₐ[K] K := eval (show ‖(1 : K)‖ ≤ 1 by simp)

theorem starts (a z : ι → K) (i) : start (line a z i) = a i := by
  simp [line, start]

theorem ends (a z : ι → K) (i) : finish (line a z i) = z i := by
  simp [line, finish, eval_var]

theorem finish_le (u : Disk K) (w : K) :
    ‖finish u - w‖ ≤ ‖u - algebraMap K (Disk K) w‖ := by
  have eq : finish (algebraMap K (Disk K) w) = w := finish.commutes w
  rw [← eq, ← map_sub, eq]
  exact norm_eval_le _ _

theorem lift_one {a z : ι → K} {r : ℝ} {w : K}
    (ha : ∀ i, ‖a i‖ ≤ 1) (hw : ‖w‖ ≤ 1) (hr : 0 ≤ r) (hu : r ≤ 1)
    (hz : ∀ i, ‖z i - a i‖ ≤ r * r)
    (P : MvPolynomial (Option ι) ℤ) (h : (atTuple a P).IsRoot w)
    (hd : r < ‖(atTuple a P).derivative.eval w‖) :
    ∃ y : Disk K, start y = w ∧ ‖finish y - w‖ ≤ r ∧ aeval (snoc (line a z) y) P = 0 := by
  obtain ⟨y, hy, near, eq⟩ := simple_root start (continuous_eval _) (starts a z)
    ha hw hr hu (fun i => (norm_line a z i).trans (hz i)) P h hd
  exact ⟨y, hy, (finish_le y w).trans near, eq⟩

end
end SectionConjecture.LogBound.Branches
