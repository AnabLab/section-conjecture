import SectionConjecture.LogBound.JointPlan.Centres.GenericExponent
import SectionConjecture.LogBound.Scales.Range

/-!
# The auxiliary scalar exponent on the issued sheet

Trsync 112–120 and trperiod 1210–1229. The repeated flag uses
the original interval of [S] 6049–6051 and 8007–8012, independently
of the moving exponent. Keep the raw grid and marker choices fixed.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid Filter Topology
open Active Active.Stage GridInputs

variable {V : Flags.Survey} {sch : V.Schedule} {u v : ℕ → ℕ}

/-- The auxiliary limit is chosen once for the raw representatives.
It works on every later grid on that sheet, in particular the very
grid witnessing the two-flag readings. No availability condition on
an arithmetic instruction is imposed at this exponent. -/
theorem GridInputs.Input.exists_scalar_exponent (Q : Input sch)
    (W : ∀ i, LocalScale (Q.engine i).arena) (B : Scales.Band)
    {E : Set ℝ} (hE : E.Countable) :
    let I := Set.Ioo (1 - 3 * B.upper) (1 - 2 * B.upper)
    ∃ r ∈ I, r ∉ E ∧
      (∀ a ≤ B.upper, B.Common a r (1 - 2 * B.upper) (1 - B.upper)) ∧
      ∀ τ : ℕ → ℝ, Tendsto τ Q.Z.U (𝓝 r) →
      ∀ {c : ℕ} (U : Ultrafilter (Stage u v c))
        (hU : Tendsto Stage.world U.toFilter World.good),
        indices hU = Q.Z.U → PreservesZero U Q.Z.U →
        ∀ᶠ q in U.toFilter, let : World := q.world
          q.read τ ∈ I ∧
          ∀ {c' : ℕ} (m : GridSystem (value u q.i) (Q.arenaAt q.i) c'),
            m.W = Q.sheetAt W q.i → m.Generic (sample τ q.i) := by
  have lo : 0 < B.upper := by unfold Scales.Band.upper; linarith only [B.gamma.1]
  have hi : 0 ≤ 1 - 3 * B.upper := by unfold Scales.Band.upper; linarith only [B.gamma.2]
  obtain ⟨r, hr, hrE, gen⟩ := Q.exists_generic (u := u) (v := v) W (b := 1 - 2 * B.upper)
    hi (by linarith) (by linarith) hE
  refine ⟨r, hr, hrE, fun _ ha => B.common ha hr.1.le hr.2.le (by linarith) (by linarith),
    fun τ hτ c U hU ind hz => ?_⟩
  filter_upwards [gen τ hτ U hU ind hz] with q hq
  let : World := q.world
  refine ⟨hq.1, fun {c'} m eq => hq.2 m fun P => ?_⟩
  rw [← eq]
  exact ⟨m.sound (north P), m.sound (south P)⟩

end SectionConjecture.LogBound
