import SectionConjecture.LogBound.SeedEstimates.Before

/-!
# Constant assignments on the same phase space

[S], `seeds:tate`, lines 8460–8499. The realization of the
single flag is common to every point of the finite net.
No clipping or change of the fixed target is needed.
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

/-- Use a constant disk before clipping. The target is the
realization at this same cast of one fixed capped state. The
cost is independent of the auxiliary sampling angle whenever
the original evaluated gates are independent of it. -/
theorem constant (w : Issued v T J A ε s a)
    (he : 0 < ε) (hJ : 0 ≤ J) (hT : 0 ≤ T) (hS : 0 ≤ S)
    (ready : Ready k m p)
    (h : ScaledContinuity c ℓ σ g d q J t)
    (hc : ∀ θ, Clear s k m.src (song θ))
    (hτ : 0 ≤ τ)
    (tests : ∀ z : B × Fin N, Tests (register ℓ σ g I song J T z) I.season.L A τ)
    (tiny : s.factor * Fintype.card (B × Fin N) * τ ≤ ε/2)
    {y : c.fuel.A Y} (cap : Caps 0 T y)
    (circle : ∀ θ, dist y (m.sample T (song θ)) ≤ ε/16 * √(Real.log k)) :
    ∀ᶠ b in I.season.L, Excess (hue Bool)
      (fun θ => dist (Aface ℓ σ g d q J t I b.n θ)
        ((fest I M).target d J b y) / uMac k b.n) 0 ε := by
  have disk : DiskAt T S (fun _ => y) := ⟨WHolo.const .., fun _ _ => cap⟩
  filter_upwards [before w he hJ hT hS ready h hc hτ tests disk circle] with b hb
  exact (hb.zero (by positivity)).mono (fun _ => le_rfl) le_rfl (by linarith)

end
end SectionConjecture.LogBound.SeedEstimates
