import SectionConjecture.LogBound.BoundaryCosts.Tate
import SectionConjecture.LogBound.SeedEstimates.Realization

/-!
# The paid estimates of one realized chart

Supplement 3, Proposition 15 with erratum A-3, and `blueprint/Proof-NativePanel.md` §4, item 2.
For a fixed realization of a chart, the moving slot is identified with a clipped seed disk
(`Install`) and the scalar slot with a realized Tate flag (`Tate`). Then:

* `rim` is the boundary estimate of the disk at the actual pair of angles (`Install.boundary`,
  pulled back along `angles u j`);
* `fixed` is the pre-clipping scalar estimate on its own marginal (`Tate.fixed`);
* `near` and `endpoint` are the pointwise disk estimates near and at the centre.

`Install.paid` assembles these into `Cost.Paid`. `paid_of_seeds` takes the moving disk from
`SeedEstimates.realization` and the scalar estimate from `SeedEstimates.constant` at one cast:
for all late casts there is a disk such that every chart installed on it, with its scalar
realized on the same cast, is paid.
-/

namespace SectionConjecture.LogBound.BoundaryCosts

noncomputable section

open Filter Topology MeasureTheory OAI.Analysis.Harmonic
open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit ShiftedLattice CAT
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost
open Construction JointPlan Flags Flags.PhaseTests
open VolumeComparison HodgeBounds.DiagramBounds
open ProductDisks

local instance : InterpolationSystem := recovery.sky

open HodgeBounds
open scoped Alphabet

section Fixed

variable [Digit] [OriginalSpaceLaws]
    {Y : Type} [PeriodBounds.Alphabet Y] [AddCommGroup Y] {P : SeedTable}
    {k : ℝ} {c : GateScale k}
    [c.fuel.Policy] [Fact (FlagTests.FlagTemplateLaws c.fuel.C)]
    {K : Type} [Field K] {ℓ : PrescribedBranch K} {σ : K →+* ℂ} {M : ℕ → Reg ℕ}
    {g : ∀ n, (counter k M n).GateEvaluation P (Fleet Bool K)}
    {d : SeedPreparation P Y} {q : Probe Y} {J t : ℝ}
    {I : c.fuel.SynchronizedShift c.fuel.A}
    {y : ℂ → c.fuel.A Y} {y₀ : c.fuel.A Y} {ε : ℝ}
    {b : (fest I M).Cast}
    {w : Regime} {n m p : ℕ}
    {v : ProductDisks.Chart w k p n}
    {a : SeedEstimates.Disk ℓ σ g d q J t I y w.L w.C ε b}
    {u : Roots n m} {j : Fin m}

/-- **The paid estimates of one realized chart.** The moving slot installed on a clipped disk
and the scalar slot realized on the same cast give the four estimates of `Cost.Paid`: the
rim at the actual pair of angles, the scalar estimate on its own marginal, and the disk
estimates near and at the centre. -/
theorem Install.paid (h : Install v a u j) (hs : Tate v ℓ σ g d q J t I y₀ b u j)
    (ha : Excess (hue Bool)
      (fun θ => dist (Aface ℓ σ g d q J t I b.n θ)
        ((fest I M).target d J b y₀) / uMac k b.n) 0 ε) :
    Cost.Paid v ε where
  rim := h.boundary
  fixed := hs.fixed ha
  near x hx := by
    rw [h.disk, h.disk, h.iso.dist_eq, h.signal]
    exact a.near x (by simpa only [neg_mul] using hx)
  endpoint := by
    rw [h.disk, h.centre, h.iso.dist_eq, h.signal]
    exact a.centre

end Fixed

section Seeds

open SeedEstimates Seating Arena SeedCompilation

variable [Digit] [OriginalSpaceLaws] [Arena.Facts]
    {Y : Type} [PeriodBounds.Alphabet Y] [AddCommGroup Y]
    {B : Type} [Fintype B] {ι : B → Type} [∀ z, Finite (ι z)]
    {N : ℕ} {R : B → ℕ → Type} {p : Plan R N}
    {k : ℝ} {c : GateScale k}
    [c.fuel.Policy] [Fact (FlagTests.FlagTemplateLaws c.fuel.C)]
    {K : Type} [Field K] {ℓ : PrescribedBranch K} {σ : K →+* ℂ} {M : ℕ → Reg ℕ}
    {g : ∀ n, (counter k M n).GateEvaluation (p.inputsOf ι) (Fleet Bool K)}
    {I : c.fuel.SynchronizedShift c.fuel.A}
    {song : Spin → BlockStates ι R c.fuel.A}
    {J T : ℝ}
    {v : Invoice ι N} {A ε τ : ℝ} {s : SeedCompilation.Stage} {a : SeedCompilation.Room}
    {m : SampleProduct ι R Y} {q : Probe Y} {t : ℝ}
    {w : Regime} {n mm P : ℕ}

/-- **Paid charts from the seed estimates at one cast.** With the inputs of the moving
estimate (`SeedEstimates.realization`, at the disk `y`) and of the scalar estimate
(`SeedEstimates.constant`, at the capped state `y₀`), for all late casts there is a clipped
disk such that every chart installed on it, with its scalar realized at `y₀` on the same
cast, is paid. -/
theorem paid_of_seeds (wi : Issued v T J A ε s a)
    (he : 0 < ε) (hJ : 0 ≤ J) (hT : 0 ≤ T) (hS : 0 ≤ ℓ.S true)
    (ready : DiagramBounds.Ready k m p)
    (inner : ∀ z : ℂ, ‖z‖ ≤ Real.exp (-w.C * k) → z ∈ specDom (ℓ.S true))
    (h : ScaledContinuity c ℓ σ g (v.order k m p) q J t)
    (hc : ∀ θ, Clear s k m.src (song θ))
    (hτ : 0 ≤ τ)
    (tests : ∀ z : B × Fin N, Tests (register ℓ σ g I song J T z) I.season.L A τ)
    (tiny : s.factor * Fintype.card (B × Fin N) * τ ≤ ε / 4)
    {y : ℂ → c.fuel.A Y} (disk : DiskAt T (ℓ.S true) y)
    (circle : ∀ θ, dist (y (swirl (ℓ.S true) θ)) (m.sample T (song θ)) ≤
      ε / 16 * √(Real.log k))
    (near : ∀ z : ℂ, ‖z‖ ≤ Real.exp (-w.C * k) →
      dist (y z) (y 0) ≤ ε / 16 * √(Real.log k))
    (sh : Shade I J (ℓ.S true) w.L (ε / 4) y)
    {y₀ : c.fuel.A Y} (cap : Caps 0 T y₀)
    (circle₀ : ∀ θ, dist y₀ (m.sample T (song θ)) ≤ ε / 16 * √(Real.log k)) :
    ∀ᶠ b in I.season.L, ∃ da : SeedEstimates.Disk ℓ σ g (v.order k m p) q J t I y w.L w.C ε b,
      ∀ (vc : ProductDisks.Chart w k P n) (u : Roots n mm) (j : Fin mm),
        Install vc da u j → Tate vc ℓ σ g (v.order k m p) q J t I y₀ b u j →
          Cost.Paid vc ε := by
  have hmov := SeedEstimates.realization wi he hJ hT hS ready inner h hc hτ tests tiny disk
    circle near sh
  have hfix := SeedEstimates.constant wi he hJ hT hS ready h hc hτ tests (by linarith) cap circle₀
  filter_upwards [hmov, hfix] with b hb hf
  obtain ⟨da⟩ := hb
  exact ⟨da, fun vc u j hi ht => hi.paid ht hf⟩

end Seeds

end
end SectionConjecture.LogBound.BoundaryCosts
