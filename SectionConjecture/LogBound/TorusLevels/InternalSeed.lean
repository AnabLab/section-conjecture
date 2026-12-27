import SectionConjecture.LogBound.TorusLevels.SeedRuns
import SectionConjecture.LogBound.MarkedCatalogue.PadRows
import SectionConjecture.LogBound.Hubs.RootCover

/-!
# The seed at the lower image of the common unit

Trchoice 407–425. Padding the rows keeps the same variables, charges
and root orders. The test is the receiver of the padded rows, while
the matched index and the seed belong to the original window.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LocalSplitting.HLeaves

open OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems HodgeBounds VolumeComparison Puiseux MarkedCharts
open MovingGates Specialize FullRows FourierGates TateSeeds Schanuel Schanuel.Presentation
open PadicSchanuel.LocalWeights VolumeComparison.PriceSelection SignedSamples PriceRows
open scoped Classical

attribute [local instance] MarkedRows.fintype MarkedRows.field MarkedRows.number
  Suite.field Suite.number Suite.finite Suite.rows Suite.cols Suite.inhabited

variable {p : ℕ} [Fact p.Prime] [HasFullValueGroup] {m h n d : ℕ} [NeZero n] [NeZero d]
  {wit : SuccessWitness p m} {A : RowFamily m}
  {k q : ℝ} {hk : 2 ≤ k} {b j o : ℕ} {B : MarkedRows hk b j m q o}
  (H : HLeaves wit (RowFamily.ofMarked B) A n d)

set_option maxHeartbeats 400000 in
/-- This is the last hypothesis of runs_at_forward at the original
internal position, before the forward position rewrite. -/
theorem seedRuns_at_internal (i : Fin m)
    (t : (H.shape (wit.oa i).2).I → GrowthBudget (RowFamily.ofMarked B).K ((RowFamily.ofMarked B).e ∘ H.ψSb))
    (store : ∀ a,
      let T := H.tmpl (wit.oa i).2 (wit.oa i).1.1 a
      Stored (RowFamily.ofMarked B).ι (t a) (seedGate T.ρS T.DS T.mS T.r T.γS T.hγS))
    (hb : ∀ a, (t a).rename H.ψSb (RowFamily.ofMarked B).e ≤ (RowFamily.ofMarked B).s)
    {c : RowLaws.Parameters} {pool : Fountain p} {l : c.Λ} (copies : WindowCopies h m)
    (F : FrostTest c ((B.pad copies).suite false) pool l)
    {ω : qbar →+* ℂ_[p]} (hσ : wit.R.σ = ω)
    (hs : RowMean.safe (blockBudget B.s B.t B.R) (units hk b j) B.S
      (c.weight l) (JointSampling.prime p) (ω.comp B.ι))
    {M N : ℕ} (slot₀ : B.L → Fin M) (cover : Hubs.RootCover p M N) (u : UnitGrid.Torus p N) :
    H.seedRuns (fun v => F.x v * ReceiverRows.restrict slot₀ (cover.lower u) v ^
      (F.wind v : ℕ)) (wit.oa i) := by
  rw [← hσ] at hs
  exact H.seedRuns_at_receiver (wit.oa i) t store hb F.one (one_le_two.trans hk)
    (((B.pad copies).suite false).bounded ⟨0, copies.pos⟩).depth F.rounded F.exactRad
    (t₀ := B.t) (R := B.R) hs F.wind slot₀ (cover.lower u)

end SectionConjecture.LogBound.LocalSplitting.HLeaves
