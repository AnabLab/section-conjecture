import SectionConjecture.LogBound.TorusLevels.PrescribedSlots

/-!
# Moving convergence at a receiver success

Combine the two moving estimates at exactly the shared tuple.
The template's seed is left as a separate, single convergence test
at the common cusp.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.LocalSplitting.HLeaves.AtRoots

open OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems HodgeBounds VolumeComparison Puiseux MarkedCharts
open MovingGates Specialize FullRows FourierGates TateSeeds
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {m n d : ℕ} [NeZero n] [NeZero d]
  {wit : SuccessWitness p m} {C A : RowFamily m} {H : HLeaves wit C A n d}
  {y : A.L → ℂ_[p]} {z : C.L → ℂ_[p]}

/-- The restrictions obtained from the prescribed slots determine
the entire argument for the arc, including zero errors and all phases. -/
theorem tuple (hy : H.AtRoots y z) :
    y ∘ H.ψa = Sum.elim wit.R.a (z ∘ H.ψb) := by
  funext i
  cases i with
  | inl x => exact hy.ha x
  | inr x => exact hy.hb x

/-- At a success apply this for each letter of the template at the
physical position of the common index. -/
theorem converges (hy : H.AtRoots y z) {o : wit.Ob} {l : wit.Λ} {P : Type}
    (T : LeafTemplate (wit.level o l) n d P) (x : ∀ v, (wit.level o l).La v)
    (ha : ∀ i f, RunConv (wit.level o l).s wit.R.σ (Sum.elim wit.R.a (z ∘ H.ψb))
      ((wit.level o l).arcWalk T.pr T.g x i f))
    (hc : ∀ i f, RunConv (wit.level o l).s' wit.R.σ (z ∘ H.ψb)
      ((wit.level o l).commonWalk T.pr T.g ((wit.level o l).matching x) i f))
    (hs : AbsoluteM wit.R.σ (z ∘ H.ψSb) (seedGate T.ρS T.DS T.mS T.r T.γS T.hγS).val) :
    T.Converges x (y ∘ H.ψa) (z ∘ H.ψb) (y ∘ H.ψSa) := by
  rw [hy.tuple, hy.hyS]
  exact ⟨ha, hc, hs⟩

end SectionConjecture.LogBound.LocalSplitting.HLeaves.AtRoots
end
