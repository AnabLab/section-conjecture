import SectionConjecture.LogBound.SeedEstimates.Configure
import SectionConjecture.LogBound.SeedEstimates.MarkedLoops
import SectionConjecture.LogBound.SeedEstimates.PathCalibration
import SectionConjecture.LogBound.TateSeeds.TateVertical

/-!
# Calibrating the issued scalar paths

Trcal 275–312. Use the traversals and the vertical comparisons for the same
one-variable mesh. All arithmetic tests concern the issued field and the mode
paid on the scalar bill.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.Program

noncomputable section

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter
open Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter ShearCalibration AnnularComparison
open scoped Grid Alphabet

attribute [local instance] instAddCommGroupXRegister instAddCommGroupLRegister
  instAddCommGroupHRegister instAlphabetLRegister instAlphabetHRegister

variable [OriginalSpaceLaws] {k η J ε : ℝ} {a : ThermalData k}
    {I : a.c.fuel.SynchronizedShift a.c.fuel.A}
    (v : Program k η J ε)
    [Arena.Facts] [∀ b, Fintype (v.ι b)] [∀ b, DecidableEq (v.ι b)]
    {L M : ℕ} {D δ : ℝ}
    (ha : wireAmplitude v.ι v.N J v.temp ≤ v.A)

local notation "bill" => v.budget.wireCost (T := v.temp) ha L D M

open HodgeState Puiseux MovingGates Transport.PeriodCalibration

/-- The traversals of the issued cusp paths give both sides on every wire.
The vertical comparison reads the private cusp signal on those same paths. -/
def calibrate_tate (hJ : 0 ≤ J) (ready : Ready k v.m v.p)
    (paid : (bill).Paid a.c.fuel η δ)
    (test : v.P.TestedData v.o v.d k η v.σ v.φ v.ℓ M)
    (paths : ∀ z, CuspPath.Family v.P v.o v.d (band v.ι v.p z))
    (cusp : v.mesh = tateMesh paths)
    (wet : ∀ z, MarkedPath.Converges (CuspPath.paths (paths z)) v.σ v.ℓ.S)
    (W : GridW a v.temp) (marks : Marks v.ι v.R) {r : ℝ}
    (banked : ∀ z, bank (band v.ι v.p z) W J ≤ (bill).e/5 * √(Real.log k))
    (rate : 0 ≤ r)
    (small : v.temp.width * (2 * wireBound v.ι v.N J + v.temp.width) *
      (2 * √(wireBound v.ι v.N J) * r) ≤ ((bill).e/2)^2)
    (walk : ∀ z θ, Nonempty (Traversal W marks r η L D δ z
      (CuspPath.paths (paths z)) (wet z) θ))
    (vertical : ∀ z, Adapter.volume (band v.ι v.p z) J v.temp.width k ≠ 0 →
      Adapter.Sight (band v.ι v.p z) (k := k) η J v.temp.width
        (CuspPath.signal (paths z) v.σ v.ℓ.S) (2 * (4 * (v.A+1) * (bill).e))) :
    v.Calibration a I (songs W marks) := by
  refine v.configure ha hJ ready paid test.fit.order test.fit.d_pos test.fit.high
    test.rate test.degree test.cover test.air ?_ ?_
  · unfold gates place
    rw [cusp]
    intro z
    rw [show (tateMesh paths z).signalAt v.σ v.ℓ.S = _ from
      CuspPath.signal_eq (paths z) v.σ v.ℓ.S]
    exact marked_loops (I := I) (paths := fun b => CuspPath.paths (paths b))
      test (wet z) (tate_signal paths a test z) hJ (le_max_left ..) rfl
      (wireWidth ready.one ready.plan z) (banked z) rate small (walk z)
  · rw [cusp]
    intro z
    rw [show (tateMesh paths z).signalAt v.σ v.ℓ.S = _ from
      CuspPath.signal_eq (paths z) v.σ v.ℓ.S]
    exact vertical z

/-- Use the exact label equations and convergence from `scalar_programs`.
The lower comparison is only required on wires of nonzero volume. -/
def calibrated_routes (hJ : 0 ≤ J) (ready : Ready k v.m v.p)
    (paid : (bill).Paid a.c.fuel η δ)
    (test : v.P.TestedData v.o v.d k η v.σ v.φ v.ℓ M)
    (paths : ∀ z, CuspPath.Family v.P v.o v.d (band v.ι v.p z))
    (cusp : v.mesh = tateMesh paths)
    (wet : ∀ z, MarkedPath.Converges (CuspPath.paths (paths z)) v.σ v.ℓ.S)
    (W : GridW a v.temp) (marks : Marks v.ι v.R) {r : ℝ}
    (banked : ∀ z, bank (band v.ι v.p z) W J ≤ (bill).e/5 * √(Real.log k))
    (rate : 0 ≤ r)
    (small : v.temp.width * (2 * wireBound v.ι v.N J + v.temp.width) *
      (2 * √(wireBound v.ι v.N J) * r) ≤ ((bill).e/2)^2)
    (walk : ∀ z θ, Nonempty (Traversal W marks r η L D δ z
      (CuspPath.paths (paths z)) (wet z) θ))
    (route : v.B × Fin v.N → CuspRoute Unit)
    (ρ : ∀ z l i, (route z).M.G →* Equiv.Perm ((band v.ι v.p z).area l i))
    (s : ∀ z l i, Fin ((route z).r.n + 1) → Equiv.Perm ((band v.ι v.p z).area l i))
    (labels : ∀ z l i, (paths z l i).toCuspRoute = (route z).labels (ρ z l i) (s z l i))
    {C : ℝ} (depth : v.ℓ.S false ≤ C * k)
    (rim : ∀ z, Adapter.volume (band v.ι v.p z) J v.temp.width k ≠ 0 →
      let b := band v.ι v.p z
      let u := route z
      CuspRoute.firstJets ≤ u.C ∧ ∃ d : ℕ,
        Nonempty (u.Rim v.P v.ℓ.S v.σ (ρ z) (s z) d) ∧
        allowance b.rank (Transit.glass b d) (6 * (100 * u.C)) v.A (J + v.temp.width)
          ((u.S.C.holes.card + 1 : ℝ) * (2 * C)) k η (v.ℓ.S false) ≤
            2 * (4 * (v.A + 1) * (bill).e)) :
    v.Calibration a I (songs W marks) := by
  refine v.calibrate_tate ha hJ ready paid test paths cusp wet W marks banked rate small walk ?_
  intro z hv
  obtain ⟨jets, d, ⟨h⟩, loss⟩ := rim z hv
  have hk : 1 < k := lt_of_lt_of_le (by norm_num) test.fit.two
  apply sight_of_uniform (zero_lt_one.trans hk) paid.pos.le (add_nonneg hJ v.temp.width_nonneg)
    ((ArchSlice.Moving.volume_on_plan hk ready.plan z).trans ha) le_rfl depth loss
  exact (route z).slices jets (labels z) (wet z) h

end
end SectionConjecture.LogBound.SeedEstimates.Program
