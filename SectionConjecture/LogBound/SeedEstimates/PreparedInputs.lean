import SectionConjecture.LogBound.SeedEstimates.SeedBudgets
import SectionConjecture.LogBound.SeedEstimates.Constant
import OAI.AlgebraicGeometry.ZilberPink.Lengths.DiskCover

/-!
# The moving and scalar estimates for an issued preparation

Proof-SeedSquare and addendum Proposition 15. The moving disk in
the geometric arena is used at its actual sampling radius. The
constant factor needs only its fixed capped value. Both estimates
use the same tolerance reserved before choosing the seating plan.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.Budget

noncomputable section

open OAI.Analysis.Harmonic
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel
open Presentation CAT ShiftedLattice Filter VolumeComparison
open HodgeBounds HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Construction
open scoped Alphabet Topology
open OAI.AlgebraicGeometry.ZilberPink

variable [Digit] [OriginalSpaceLaws] [Arena.Facts]
    {Y : Type} [PeriodBounds.Alphabet Y] [AddCommGroup Y]
    {B : Type} [Fintype B] {ι : B → Type} [∀ z, Finite (ι z)]
    {N : ℕ} {R : B → ℕ → Type} {p : Plan R N}
    {k : ℝ} {c : GateScale k}
    [c.fuel.Policy] [Fact (FlagTests.FlagTemplateLaws c.fuel.C)]
    {K : Type} [Field K] {ℓ : PrescribedBranch K} {σ : K →+* ℂ} {M : ℕ → Reg ℕ}
    {g : ∀ n, (counter k M n).GateEvaluation (p.inputsOf ι) (Fleet Bool K)}
    {I : c.fuel.SynchronizedShift c.fuel.A}
    {T J A ε : ℝ} {m : SampleProduct ι R Y} {q : Probe Y} {t : ℝ}
    (d : Budget ι N T J A ε)

local notation "S" => ℓ.S true
local notation "prep" => d.invoice.order k m p

/-- The full-circle specialization of the seeds at this height. -/
def phases (size : ℝ) (state : ℂ → ℝ → BlockStates ι R c.fuel.A) (arg : Spin → ℝ)
    (θ : Spin) : BlockStates ι R c.fuel.A :=
  state (swirl size θ) (arg θ)

/-- A single strip allowance for every moving preparation of
this format. It can be enlarged before choosing the regime. -/
theorem shade_of_width {L : ℝ} (he : 0 < ε) (hJ : 0 ≤ J) (hT : 0 ≤ T)
    (ready : Ready k m p)
    (span : Lengths.span ((N : ℝ) * N) T J (ε/4) ≤ L)
    {S₀ : ℝ} {y : ℂ → c.fuel.A Y} (disk : DiskAt T S₀ y) :
    Shade I J S₀ L (ε/4) y := by
  have hY := m.pat.width_le.trans (ready.fits.width_le ready.one)
  have hk : 1 < k := one_lt_two.trans_le c.large
  filter_upwards [Lengths.shade (by positivity : 0 ≤ (N : ℝ) * N) hT hJ
    (by positivity : 0 < ε/4) I hY disk] with b hb
  obtain ⟨f, hf, ⟨z, hz⟩, h⟩ := hb
  exact ⟨f, hf, ⟨z, fun u hu => (hz u hu).mono
    (mul_le_mul_of_nonneg_right span (signal_pos hk _).le)⟩, h⟩

set_option maxHeartbeats 400000 in
/-- Use the actual geometric specialization and its central
estimate. The sector can be restricted to the logarithm labels
of this marking. -/
theorem moving (he : 0 < ε) (hJ : 0 ≤ J) (hT : 0 ≤ T)
    (ready : Ready k m p) (hs : d.stage.s ≤ √(Real.log k))
    {w : Regime} {e : ℝ} (power : S = k ^ e) (exponent : e ≤ w.βmax)
    (inner : ∀ β ≤ w.βmax, ∀ z : ℂ, ‖z‖ ≤ Real.exp (-w.C * k) → z ∈ specDom (k ^ β))
    (h : ScaledContinuity c ℓ σ g prep q J t)
    {state : ℂ → ℝ → BlockStates ι R c.fuel.A} {arg : Spin → ℝ}
    (defect : ∀ θ, (phases S state arg θ).Still T (d.η * Real.log k))
    (tests : ∀ z : B × Fin N, Tests (register ℓ σ g I (phases S state arg) J T z)
      I.season.L A d.τ)
    {y : ℂ → c.fuel.A Y} {sector : Set ℝ} (ha : ∀ θ, arg θ ∈ sector)
    (geom : SpecAt T k S w.C (ε/16) (fun z u => m.sample T (state z u)) y sector)
    (span : Lengths.span ((N : ℝ) * N) T J (ε/4) ≤ w.L) :
    ∀ᶠ b in I.season.L, Nonempty (Disk ℓ σ g prep q J t I y w.L w.C ε b) := by
  have hS : 0 ≤ S := power.symm ▸ Real.rpow_nonneg (zero_le_one.trans ready.one) e
  have disk : DiskAt T S y := ⟨geom.holo, geom.caps⟩
  have sh := shade_of_width (I := I) he hJ hT ready span disk
  refine realization (song := phases S state arg) (I := I) (y := y) d.issued he hJ hT hS ready ?_ h
    (fun θ => d.clear hT ready.one hs ready.fits (defect θ)) d.τpos.le tests d.tiny
    disk ?_ geom.center sh
  · rw [power]
    exact inner e exponent
  · exact fun θ => geom.circle _ (norm_swirl S θ) _ (ha θ)

/-- The scalar seed uses the constant capped value in the same
arena and at the same cast as its arithmetic gates. -/
theorem scalar (he : 0 < ε) (hJ : 0 ≤ J) (hT : 0 ≤ T) (hS : 0 ≤ S)
    (ready : Ready k m p) (hs : d.stage.s ≤ √(Real.log k))
    (h : ScaledContinuity c ℓ σ g prep q J t)
    {song : Spin → BlockStates ι R c.fuel.A}
    (defect : ∀ θ, (song θ).Still T (d.η * Real.log k))
    (tests : ∀ z : B × Fin N, Tests (register ℓ σ g I song J T z) I.season.L A d.τ)
    {y : c.fuel.A Y} (cap : Caps 0 T y)
    (circle : ∀ θ, dist y (m.sample T (song θ)) ≤ ε/16 * √(Real.log k)) :
    ∀ᶠ b in I.season.L, Excess (hue Bool)
      (fun θ => dist (Aface ℓ σ g prep q J t I b.n θ)
        ((fest I M).target prep J b y) / uMac k b.n) 0 ε := by
  exact constant d.issued he hJ hT hS ready h
    (fun θ => d.clear hT ready.one hs ready.fits (defect θ)) d.τpos.le tests
    (d.tiny.trans (by linarith)) cap circle

end
end SectionConjecture.LogBound.SeedEstimates.Budget
