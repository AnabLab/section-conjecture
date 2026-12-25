import SectionConjecture.LogBound.SeedEstimates.Slots

/-!
# The unclipped comparison for a prepared diagram

[M], end of §K3.6, and [S], lines 8445–8499. Separate the
preliminary comparison to the realized target, before applying
any clipping.
-/

namespace SectionConjecture.LogBound.SeedEstimates

noncomputable section

open OAI.Analysis.Harmonic
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel
open Presentation CAT ShiftedLattice Filter VolumeComparison
open HodgeBounds HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation
open scoped Alphabet Topology

variable [Digit] [OriginalSpaceLaws] [Arena.Facts]
    {Y : Type} [PeriodBounds.Alphabet Y] [AddCommGroup Y]
    {B : Type} [Fintype B] {ι : B → Type} [∀ z, Finite (ι z)]
    {N : ℕ} {R : B → ℕ → Type} {p : Plan R N}
    {k : ℝ} {c : GateScale k}
    [c.fuel.Policy] [Fact (FlagTests.FlagTemplateLaws c.fuel.C)]
    {K : Type} [Field K] (ℓ : PrescribedBranch K) (σ : K →+* ℂ) {M : ℕ → Reg ℕ}
    (g : ∀ n, (counter k M n).GateEvaluation (p.inputsOf ι) (Fleet Bool K))
    (I : c.fuel.SynchronizedShift c.fuel.A)
    (song : Spin → BlockStates ι R c.fuel.A)
    (J T : ℝ)

variable {ℓ σ g I song J T}
    {v : Invoice ι N} {A ε L C' τ : ℝ} {s : SeedCompilation.Stage} {a : SeedCompilation.Room}
    {m : SampleProduct ι R Y} {q : Probe Y} {t : ℝ}

local notation "S" => ℓ.S true
local notation "d" => v.order k m p

/-- Apply the prepared seed computation at a single, fixed
phase pair. The threshold for the cast may depend on the pair.
This isolates the part of `DiagramBounds.curtain` before
interpolation, needed also for [S], `seeds:tate`. -/
theorem point (w : Issued v T J A ε s a)
    (he : 0 < ε) (hJ : 0 ≤ J) (hT : 0 ≤ T) (hS : 0 ≤ S) (ready : Ready k m p)
    {y : ℂ → c.fuel.A Y} (disk : DiskAt T S y)
    (θ : Spin) (hc : Clear s k m.src (song θ))
    (hay : dist (y (swirl S θ)) (m.sample T (song θ)) ≤ ε/16 * √(Real.log k)) :
    ∀ᶠ b in I.season.L, charge ℓ σ g d q J t I y b θ ≤
      s.factor * ∑ z, slotFee ℓ σ g I song J T a.t z b θ + ε/4 := by
  have hk : 1 < k := lt_of_lt_of_le (by norm_num) c.large
  obtain rfl := w.hT
  obtain rfl := w.hJ
  have ha := (div_le_iff₀ (Real.sqrt_pos.mpr (Real.log_pos hk))).mpr hay
  rw [dist_comm] at ha
  have hc' : s.ε + dist (m.sample s.T (song θ)) (y (swirl S θ)) /
      √(Real.log k) < ε / 4 := by
    rw [w.prec]
    linarith
  have h := Ordered.after (heated I M) (w.secure ready) hk hT hJ hc
    ((fest I M).lit ι p (act ℓ σ g I θ) Fact.out (heated I M) hJ hT a.t (song θ))
    (disk.caps _ (swirl_mem hS θ)) hc'
  filter_upwards [h] with b hb
  rw [charge, Aface_eq]
  exact hb

/-- The cost to the original target, with the per-wire
allowance multiplied by the number of slots and the factor
of the expression. It applies also to an unchanging target. -/
theorem before (w : Issued v T J A ε s a)
    (he : 0 < ε) (hJ : 0 ≤ J) (hT : 0 ≤ T) (hS : 0 ≤ S)
    (ready : Ready k m p)
    (h : ScaledContinuity c ℓ σ g d q J t)
    (hc : ∀ θ, Clear s k m.src (song θ))
    (hτ : 0 ≤ τ)
    (tests : ∀ z : B × Fin N, Tests (register ℓ σ g I song J T z) I.season.L A τ)
    {y : ℂ → c.fuel.A Y} (disk : DiskAt T S y)
    (circle : ∀ θ, dist (y (swirl S θ)) (m.sample T (song θ)) ≤ ε/16 * √(Real.log k)) :
    ∀ᶠ b in I.season.L, Excess (hue Bool) (charge ℓ σ g d q J t I y b)
      (ε/2) (s.factor * Fintype.card (B × Fin N) * τ) := by
  have hk : 1 < k := lt_of_lt_of_le (by norm_num) c.large
  have tips := slot_costs ℓ σ g I song J T hτ tests a.t w.t_pos
  exact mesh_run he s.factor_pos.le
    (h.close_charge disk hS hJ hk (by positivity))
    (fun θ => point w he hJ hT hS ready disk θ (hc θ) (circle θ))
    tips w.covers le_rfl

end
end SectionConjecture.LogBound.SeedEstimates
