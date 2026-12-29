import SectionConjecture.LogBound.SeedEstimates.Clipping

/-!
# A common clipped disk at a lift

In (P1) the markings may give different boundary estimates. Intersect their
events before choosing the geometric disk. After placing it in the common
space, both the disk and the target at zero agree across all occurrences.
-/

namespace SectionConjecture.LogBound.SeedEstimates

noncomputable section

open OAI.Analysis.Harmonic
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel
open Presentation CAT ShiftedLattice Filter VolumeComparison
open HodgeBounds HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open scoped Alphabet Topology

variable [Digit] [OriginalSpaceLaws] [Arena.Facts]
    {Y : Type} [PeriodBounds.Alphabet Y] [AddCommGroup Y]
    {k : ℝ} {c : GateScale k}
    [c.fuel.Policy] [Fact (FlagTests.FlagTemplateLaws c.fuel.C)]
    {K : Type} [Field K] {M : ℕ → Reg ℕ}
    {J : ℝ}
    {I : c.fuel.SynchronizedShift c.fuel.A}
    {y : ℂ → c.fuel.A Y} {T L C' ε : ℝ}

local notation "r" => fest I M

/-- All occurrences over the lift are included, even if two refer to
the same gate. Both sides of every comparison use this one cast.
The active output has already been reset to the nominated coordinates. -/
theorem common_clip {Γ : Type*} [Finite Γ] [Nonempty Γ] {S₀ : ℝ}
    (l : Γ → PrescribedBranch K) (em : Γ → K →+* ℂ)
    (tab : Γ → SeedTable)
    (gate : ∀ j n, (counter k M n).GateEvaluation (tab j) (Fleet Bool K))
    (prep : ∀ j, SeedPreparation (tab j) Y) (probe : Γ → Probe Y) (fee : Γ → ℝ)
    (depth : ∀ j, (l j).S true = S₀) (hS : 0 ≤ S₀) (hJ : 0 ≤ J) (he : 0 < ε)
    (inner : ∀ s : ℂ, ‖s‖ ≤ Real.exp (-C' * k) → s ∈ specDom S₀)
    (hy : DiskAt T S₀ y)
    (near : ∀ s : ℂ, ‖s‖ ≤ Real.exp (-C' * k) →
      dist (y s) (y 0) ≤ (ε/16) * √(Real.log k))
    (sh : Shade I J S₀ L (ε/4) y)
    (hp : ∀ j, ∀ᶠ b in I.season.L, Excess (hue Bool)
      (charge (l j) (em j) (gate j) (prep j) (probe j) J (fee j) I y b) (ε/2) (ε/4)) :
    ∀ᶠ b in I.season.L, ∃ f, ClippedAt M I J S₀ L ε y b f ∧
      ∀ {X : Type*} (put : ∀ j, (r).hall (prep j) b.n → X)
        (place : AuxiliaryCompletion c.fuel.C c.fuel.Bin (c.fuel.page b.n Y) → X),
        (∀ j x, put j ((r).adorn (prep j) b.n x) = place x) →
        ∃ (G : ℂ → X) (target : X),
          G = place ∘ f ∧ target = place (b.act (thaw I.G J (y 0))).val ∧
          ∀ j, ∃ D : Disk (l j) (em j) (gate j) (prep j) (probe j) J (fee j) I y L C' ε b,
            D.f = (r).adorn (prep j) b.n ∘ f ∧
            put j ∘ D.f = G ∧ put j ((r).target (prep j) J b (y 0)) = target := by
  have each (j : Γ) :
      ∀ᶠ b in I.season.L, ∀ f, ClippedAt M I J S₀ L ε y b f →
        ∃ D : Disk (l j) (em j) (gate j) (prep j) (probe j) J (fee j) I y L C' ε b,
          D.f = fun z => (r).adorn (prep j) b.n (f z) := by
    rw [← depth j]
    exact pad_to_clip (by rw [depth]; exact hS) hJ he
      (by rw [depth]; exact inner) (by rw [depth]; exact hy) near (hp j)
  filter_upwards [sh, eventually_all.mpr each] with b hclip hall
  obtain ⟨f, hf⟩ := hclip
  refine ⟨f, hf, ?_⟩
  intro X put place agree
  refine ⟨place ∘ f, place (b.act (thaw I.G J (y 0))).val, rfl, rfl, ?_⟩
  intro j
  obtain ⟨D, hD⟩ := hall j f hf
  refine ⟨D, hD, ?_, agree j _⟩
  exact funext fun z => by rw [Function.comp_apply, hD]; exact agree j (f z)
