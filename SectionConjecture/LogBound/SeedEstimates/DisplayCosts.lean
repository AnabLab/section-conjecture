import SectionConjecture.LogBound.JointPlan.Centres.ProbeState
import SectionConjecture.LogBound.SeedEstimates.CirclePattern

/-!
# Costs after the final change to the display

Both filtrations are carried by the same surjection, so their common
degree bound is preserved. The real gauge is compared with the specified
marker case without tying its cost to the filtration degrees.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed

open OAI.AlgebraicGeometry.ZilberPink Availability
open OAI.NumberTheory.Transcendence Groups Matrix MatrixApprox PeriodBounds
open Nonstandard Grid PadCalculus
open JointPlan.ProbeState (powers_cost powers_close)

variable [M : World] [Arith M] [BandRules M]
    {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {k : ★ℝ} {Y E : Case J} {X : Case I} {w : J → ℝ}

/-- The power comparison uses a single finite maximum for all marker weights. -/
theorem marker_bound (hk : Huge k) (mark : Active.Markers k E w) :
    ∃ n : ℕ, Both (Cost k n) E.D := by
  have : Giant k := ⟨hk⟩
  let u := fun j => realEmbed (w j)
  have lim (j : J) : Limited (u j) := Limited.map_real realEmbed _
  choose b hb using fun j => show ∃ n : ℕ, |u j| ≤ n from lim j
  let n := Finset.univ.sup b
  have bound (j : J) : |u j| ≤ n :=
    (hb j).trans (Nat.cast_le.mpr (Finset.le_sup (f := b) (Finset.mem_univ j)))
  have hz := powers_close hk mark lim (fun j => (st_map_real realEmbed (w j)).symm)
  refine ⟨n, ?_⟩
  simpa using (powers_cost hk bound).mul hz.symm.both

/-- The cases on the new columns are good at each sampled argument. -/
theorem good_of_display (hk : Huge k) (mark : Active.Markers k E w)
    (gauge : GaugeClose (Subpower k) Y.D E.D)
    {A : Matrix J I (★ℂ)} {B : Matrix I J (★ℂ)} (ab : A * B = 1)
    (hx : X.Good k) (active : Y.F = FlagInterpolation.push A X.F)
    (dormant : Y.G = FlagInterpolation.push A X.G) : Y.Good k := by
  have : Giant k := ⟨hk⟩
  obtain ⟨n, hn⟩ := marker_bound hk mark
  obtain ⟨m, hm⟩ := hx
  have surj : Function.Surjective A.mulVec :=
    Matrix.mulVec_surjective_iff_exists_right_inverse.mpr ⟨B, ab⟩
  have hy : Both (Cost k n) Y.D := by simpa using hn.mul gauge.symm.both
  refine ⟨max m n, ?_, ?_, hy.relax (.cost (Nat.cast_le.mpr (le_max_right ..)))⟩
  · rw [active]
    exact (hm.active.image surj).mono (le_max_left ..)
  · rw [dormant]
    exact (hm.dormant.image surj).mono (le_max_left ..)

end SectionConjecture.LogBound.SeedEstimates.CircleSeed
