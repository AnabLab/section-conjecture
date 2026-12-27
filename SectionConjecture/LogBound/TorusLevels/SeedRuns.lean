import SectionConjecture.LogBound.LocalSplitting.StoredAtCusp
import SectionConjecture.LogBound.TorusLevels.ForwardWalk

/-!
# The seed test of the matched walk

Trmean 190–205 and Proof-InternalSpecialization §1. The template uses
the seed of its window before preparation. The lifted walk, its common
partner and the internal receiver see the same cusp through the
prescribed axes.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LocalSplitting.HLeaves

open OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems HodgeBounds VolumeComparison Puiseux MarkedCharts
open MovingGates Specialize FullRows FourierGates TateSeeds Schanuel Schanuel.Presentation Arith
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {m n d : ℕ} [NeZero n] [NeZero d]
  {wit : SuccessWitness p m} {C A : RowFamily m} (H : HLeaves wit C A n d)
  (x : wit.Common × Fin wit.windows)

/-- Use the native one-variable budgets of issued_fares before taking
the supremum over windows and markings. The second hypothesis is the
right component of GroupBudget.merge_le for this position and letter. -/
theorem seedRuns_of_stored
    (t : (H.shape x.2).I → GrowthBudget C.K (C.e ∘ H.ψSb))
    (store : ∀ b,
      let T := H.tmpl x.2 x.1.1 b
      Stored C.ι (t b) (seedGate T.ρS T.DS T.mS T.r T.γS T.hγS))
    (hb : ∀ b, (t b).rename H.ψSb C.e ≤ C.s)
    {z : C.L → ℂ_[p]} {r : C.L → ℝ}
    (hz : ∀ j, ‖z j‖ = rad C.e r j)
    (hs : ∀ j, C.s.h (some (primeAt p)) (wit.R.σ.comp C.ι) j < r j) :
    H.seedRuns z x := by
  intro b
  exact (stored_at_cusp (ψ := H.ψSb) (ω := wit.R.σ) (r := r) (z := z)
    (store b) (hb b) (hz _) (hs _)).1

/-- At the actual windings and the lowered unit of the root cover.
Use the common FrostTest's one, rounded and exactRad and the safe event
for the very same packet embedding. -/
theorem seedRuns_at_receiver
    (t : (H.shape x.2).I → GrowthBudget C.K (C.e ∘ H.ψSb))
    (store : ∀ b,
      let T := H.tmpl x.2 x.1.1 b
      Stored C.ι (t b) (seedGate T.ρS T.DS T.mS T.r T.γS T.hγS))
    (hb : ∀ b, (t b).rename H.ψSb C.e ≤ C.s)
    {S W : C.L → ℝ} {k a : ℝ} {D : Level}
    (ha : 1 ≤ a) (hk : 1 ≤ k) (hS : ∀ j, 0 < S j)
    (hr : Rounded S a k W) {z : C.L → ℂ_[p]} (hz : ∀ j, ‖z j‖ = rad C.e W j)
    {t₀ : GrowthBudget C.K C.e} {R : ℕ}
    (hs : RowMean.safe (blockBudget C.s t₀ R) D S a (some (primeAt p))
      (wit.R.σ.comp C.ι))
    {N : ℕ} (wind : C.L → ℕ+) (slot : C.L → Fin N) (u : UnitGrid.Torus p N) :
    H.seedRuns (fun j => z j * ReceiverRows.restrict slot u j ^ (wind j : ℕ)) x := by
  have hpos := zero_lt_one.trans_le ha
  refine H.seedRuns_of_stored x t store hb (r := W) ?_ ?_
  · intro j
    exact (norm_swirl z (fun l => (wind l : ℕ)) slot u j).trans (hz j)
  · intro j
    have h := (le_blockBudget C.s t₀ R).2.2 (some (primeAt p)) (wit.R.σ.comp C.ι) j
    exact h.trans_lt (h_lt_of_valid hpos hS (RowMean.valid hS hpos.le hs).2.2
      (fun l => (rounded_bounds hpos hk hS hr l).1) j)

end SectionConjecture.LogBound.LocalSplitting.HLeaves
