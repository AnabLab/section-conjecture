import SectionConjecture.LogBound.SeedEstimates.MarkerBank
import SectionConjecture.LogBound.Flags.Amplitude

/-!
# Grid edges at the dyadic amplitude

Trcal 238–258. Require the edge cost on the weight-zero
antidiagonal to be bounded by the square of each fixed mode
before running the amplitude diagonal. Leave one step after
the largest weight used by a pairing.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.HodgeState

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds LimitStates Schanuel Schanuel.MovingFlags Filter Topology
open Transport Transport.PeriodCalibration Flags
open scoped Grid Alphabet

variable {α : Type} {A : Batch α} {K : LogScale A.U}
    {N : ℕ} {t : Therm} {W : Square A t} {s : ℕ → ℝ}

/-- A test made at the original grid representatives, before choosing
the moving bands or the selected smooth pairings. -/
def EdgeTest {a : Arena} (N : ℕ) (g : ℤ → ComplexState a t Unit) (k : ℝ) (m : ℕ) : Prop :=
  ∀ j : ℤ, j.natAbs < N →
    Protocol.edgeH g j ≤ (Amplitude.dyadic m)^2 * (Real.log k / k)

/-- This extra readiness condition is eventual at every fixed dyadic
mode. Both ends of the edge are inside the square. -/
theorem edge_test [Arena.Facts] (core : PeriodBounds.Grid.Core Vec.gauge K N s W) (m : ℕ) :
    ∀ᶠ i in A.U, EdgeTest N (Vec.line W i 0) (K.height i) m := by
  let f (j : ℤ) := (j, 0 - j)
  have hj (j : ℤ) (h : j.natAbs < N) :
      PeriodBounds.Grid.Diag N (f j) (f (j + 1)) := by
    refine ⟨?_, ?_, Prod.ext rfl (by simp only [f, Prod.snd_add]; ring)⟩ <;>
      simp only [PeriodBounds.Grid.In, f] <;> omega
  have test (j : ℤ) : ∀ᶠ i in A.U, j.natAbs < N →
      Protocol.edgeH (Vec.line W i 0) j ≤
        (Amplitude.dyadic m)^2 * (Real.log (K.height i) / K.height i) := by
    by_cases h : j.natAbs < N
    · have hp : 0 < (Amplitude.dyadic m)^2 := by unfold Amplitude.dyadic; positivity
      filter_upwards [(core.energy (hj j h)).eventually (ge_mem_nhds hp),
        K.grows.eventually (eventually_gt_atTop 1)] with i hi hk _
      have hpos := zero_lt_one.trans hk
      have hlog := Real.log_pos hk
      rw [← mul_div_assoc, le_div_iff₀ hpos, mul_comm _ (K.height i),
        ← div_le_iff₀ hlog, ← div_mul_eq_mul_div]
      exact hi
    · exact Eventually.of_forall fun _ hn => False.elim (h hn)
  filter_upwards [(eventually_all_finset (Finset.Icc (-(N : ℤ)) N)).mpr fun j _ => test j]
    with i hi j hj
  exact hi j (Finset.mem_Icc.mpr (by omega)) hj

end
end SectionConjecture.LogBound.SeedEstimates.HodgeState
