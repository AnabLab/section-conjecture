import SectionConjecture.LogBound.PlaneAnchor.PeriodBlocks
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux.Setting

/-!
# Removing the logarithm on one return

Trperiod, Lemma `lem:gen`, C2.14–16 of #2721. The two readings of the
same ordered pieces differ by their slope. Thus the untwisted period
of an individual row tends to the sum of its finite parts, without any
choice of an entire basis of geometric representatives.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PeriodBlock

open Matrix Filter
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open scoped Topology

variable {n X Z : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {x : X} {w : X → ℂ} {q : Z} (D : PeriodBlock n x w q)

/-- One row of ordered integrals at the specified logarithm. -/
def integrated (y : X) (z : ℂ) (j : n) : ℂ :=
  ∑ r, ∫ t in (0 : ℝ)..1, D.density j r y z t

private theorem subtract_turn [Fintype n] :
    ∀ᶠ y in 𝓝 x, ∀ z : ℂ, Puiseux.q z = w y →
      D.integrated y z - z • (D.integrated y (z + 1) - D.integrated y z) =
        fun j => ∑ r, D.finitePart j r y := by
  have all := eventually_all.mpr fun j => eventually_all.mpr fun r => (D.expansion j r).formula
  filter_upwards [all] with y hy
  intro z hz
  funext j
  have hz' : Puiseux.q (z + 1) = w y := (Puiseux.q_add_one z).trans hz
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, integrated,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [(hy j r z hz).2, (hy j r (z + 1) hz').2]
  ring

/-- The marked change is on the left. Read its action on the given row
before subtracting the logarithm, so no individual leg has to be untwisted. -/
theorem finite_row [Fintype n] [DecidableEq n] {T : Type} {l : Filter T}
    {c : T → X} {z : T → ℂ} (hc : Tendsto c l (𝓝 x))
    (log : ∀ᶠ i in l, Puiseux.q (z i) = w (c i))
    (r : n → ℂ) (N : Matrix n n ℂ) (A : T → Matrix n n ℂ)
    (read : ∀ᶠ i in l, r ᵥ* A i = D.integrated (c i) (z i) ∧
      r ᵥ* ((1 + N) * A i) = D.integrated (c i) (z i + 1)) :
    Tendsto (fun i => r ᵥ* ((1 - z i • N) * A i)) l (𝓝 (fun j => D.total j q)) := by
  have h : Tendsto (fun i j => ∑ k, D.finitePart j k (c i)) l
      (𝓝 (fun j => D.total j q)) := by
    refine tendsto_pi_nhds.mpr fun j => ?_
    rw [← D.total_at_face j]
    exact tendsto_finsetSum _ fun k _ =>
      (D.expansion j k).regular.continuousAt.tendsto.comp hc
  refine h.congr' ?_
  filter_upwards [log, read, hc.eventually D.subtract_turn] with i hi hr ht
  have e : N * A i = (1 + N) * A i - A i := by
    rw [Matrix.add_mul, Matrix.one_mul, add_sub_cancel_left]
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, e, vecMul_sub, vecMul_smul,
    vecMul_sub, hr.1, hr.2]
  exact (ht _ hi).symm

end SectionConjecture.LogBound.PlaneAnchor.PeriodBlock
