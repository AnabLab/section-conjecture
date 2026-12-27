import SectionConjecture.LogBound.TorusLevels.ActualWalk

/-!
# Applying the two receiver walk estimates at the issued positions

The arc estimate uses the physical forward position. The common estimate
uses the original internal index, including its moving fare and seed.
The successful pairing gives all dependent index identifications.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.LocalSplitting.HLeaves

open OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems HodgeBounds VolumeComparison Puiseux MarkedCharts
open MovingGates Specialize FullRows FourierGates TateSeeds
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {m n d : ℕ} [NeZero n] [NeZero d]
  {wit : SuccessWitness p m} {C A : RowFamily m} (H : HLeaves wit C A n d)
  {y : A.L → ℂ_[p]} {z : C.L → ℂ_[p]}

def arcRuns (z : C.L → ℂ_[p]) (x : wit.Arc × Fin wit.windows) : Prop :=
  ∀ b : (H.shape x.2).I,
    let T := H.tmpl x.2 (wit.pair x.1.1) b
    let w := wit.level (wit.pair x.1.1) (H.lev x.2 b)
    ∀ i f, RunConv w.s wit.R.σ (Sum.elim wit.R.a (z ∘ H.ψb))
      (w.arcWalk T.pr T.g (x.1.2 _) i f)

def commonRuns (z : C.L → ℂ_[p]) (x : wit.Common × Fin wit.windows) : Prop :=
  ∀ b : (H.shape x.2).I,
    let T := H.tmpl x.2 x.1.1 b
    let w := wit.level x.1.1 (H.lev x.2 b)
    ∀ i f, RunConv w.s' wit.R.σ (z ∘ H.ψb)
      (w.commonWalk T.pr T.g (x.1.2 _) i f)

def seedRuns (z : C.L → ℂ_[p]) (x : wit.Common × Fin wit.windows) : Prop :=
  ∀ b : (H.shape x.2).I,
    let T := H.tmpl x.2 x.1.1 b
    AbsoluteM wit.R.σ (z ∘ H.ψSb) (seedGate T.ρS T.DS T.mS T.r T.γS T.hγS).val

/-- The convergence premise of hV_at_forward at one actual success. -/
theorem runs_at_forward (hy : H.AtRoots y z) (i : Fin m)
    (ha : H.arcRuns z (wit.ob (wit.lists.forward i)))
    (hc : H.commonRuns z (wit.oa i)) (hs : H.seedRuns z (wit.oa i)) :
    let x := wit.ob (wit.lists.forward i)
    ∀ b, (H.tmpl x.2 (wit.pair x.1.1) b).Converges (x.1.2 _)
      (y ∘ H.ψa) (z ∘ H.ψb) (y ∘ H.ψSa) := by
  rw [← wit.forward_position i] at hc hs
  intro x b
  exact hy.converges (o := wit.pair x.1.1) (l := H.lev x.2 b)
    (H.tmpl x.2 (wit.pair x.1.1) b) (x.1.2 _) (ha b) (hc b) (hs b)

end SectionConjecture.LogBound.LocalSplitting.HLeaves
end
