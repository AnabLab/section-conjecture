import SectionConjecture.LogBound.SeedEstimates.Clipping

/-!
# The moving estimates for the prepared diagram

Supplement 3, Proposition 15 (P1) and [M], `lem:K3prep`.
Use the finite net for each register, then the price and
continuity statements of the compilation.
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

/-- The three moving estimates on the actual cast. The input
for each wire consists of the three side estimates at fixed
phases, continuity of the diagonal and one exit estimate. No
bound on the cost of the combined seed diagram is assumed. -/
theorem realization (w : Issued v T J A ε s a)
    (he : 0 < ε) (hJ : 0 ≤ J) (hT : 0 ≤ T) (ht : 0 ≤ t) (hS : 0 ≤ S)
    (ready : Ready k m p)
    (inner : ∀ z : ℂ, ‖z‖ ≤ Real.exp (-C' * k) → z ∈ specDom S)
    (h : ScaledContinuity c ℓ σ g d q J t)
    (hc : ∀ θ, Clear s k m.src (song θ))
    (hτ : 0 ≤ τ)
    (tests : ∀ z : B × Fin N, Tests (register ℓ σ g I song J T z) I.season.L A τ)
    (tiny : s.factor * Fintype.card (B × Fin N) * τ ≤ ε/4)
    {y : ℂ → c.fuel.A Y} (disk : DiskAt T S y)
    (circle : ∀ θ, dist (y (swirl S θ)) (m.sample T (song θ)) ≤ ε/16 * √(Real.log k))
    (near : ∀ z : ℂ, ‖z‖ ≤ Real.exp (-C' * k) →
      dist (y z) (y 0) ≤ ε/16 * √(Real.log k))
    (sh : Shade I J S L (ε/4) y) :
    ∀ᶠ b in I.season.L, Nonempty (Disk ℓ σ g d q J t I y L C' ε b) := by
  apply pad hS hJ he inner disk near sh
  have tip := slot_costs ℓ σ g I song J T hτ tests a.t w.t_pos
  have H := curtain w he hJ hT ht hS ready inner h hc tip (le_min tiny tiny)
    disk circle near sh
  exact H.mono fun _ hb => hb.hp

end
end SectionConjecture.LogBound.SeedEstimates
