import SectionConjecture.LogBound.FullRows.CompiledMarked
import SectionConjecture.LogBound.MarkedCatalogue.GridScores
import SectionConjecture.LogBound.TorusLevels.InternalRows

/-!
# The receiver's own site and scores

Trmean 190–205 and trsync 165–176. The best value and the selected
value use the same marked row, with the same site and scalar vector.
Take these fields from the original test, even if there are several
choices of exact column scores.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound

noncomputable section

open Matrix OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux
open PadicSchanuel.LocalWeights Schanuel Schanuel.Presentation Schanuel.Window
open Schanuel.Pairing Pivot PriceRows FullRows
open scoped Classical Kronecker

variable {p : ℕ} [Fact p.Prime] [HasFullValueGroup] {J K : Type} [Field K] [NumberField K]
  [Fintype J] {N : ℕ} {θ : ℝ}

/-- Use the site of the test and exactly the scalars used by
`FrostTest.ofScores`, at either sign. -/
def FullRows.RowData.hub (d : RowData J K) (q : ℝ) (sign : Bool) (σ : K →+* ℂ_[p])
    (x : J → ℂ_[p]) (wind : J → ℕ) (slot : J → Fin N)
    (Pr : NonarchimedeanPrice ℂ_[p] θ) : Hubs.Row p N :=
  letI : Nonempty (Rows d.u d.v) := ⟨Sum.inl none⟩
  let t := (d.mark sign q).test
  ReceiverRows.row t ⟨_, t.nonempty.choose_spec⟩ σ
    (frostScalars p t.score θ) x wind slot (fun _ => padicRound_ne_zero p _) Pr

namespace SignedSamples.MarkedRows

open JointPlan RowLaws VolumeComparison.PriceSelection FrostTest
attribute [local instance] Suite.field Suite.number Suite.finite Suite.rows Suite.cols
  Suite.inhabited MarkedRows.field MarkedRows.number MarkedRows.fintype Parameters.finite

variable {κ : ℝ} {hk : 2 ≤ κ} {b j h : ℕ} {q : ℝ}
    {c : Parameters} (B : MarkedRows hk b j h q (c.ordinary + c.privateDim))
    (pool : Fountain p) (hb : 3 ≤ b) (u : {u : c.Λ // 1 ≤ c.weight u}) (sign : Bool)
    {I : Type} (z : Frost c b I p) (v : Fin h)

/-- The row used at the successful sample is the original test with
these canonical choices, including its windings and charge. -/
theorem receiver_hub :
    let F := B.receiver c pool hb u sign
    letI : Nonempty ((B.suite sign).Q v) := ⟨Sum.inl none⟩
    F.row v B.slot z = (B.rows v).hub q sign ((price c b u.val z).1.comp B.ι)
      F.x (fun i => (B.wind i : ℕ)) B.slot (price c b u.val z).2 := by
  rfl

end SignedSamples.MarkedRows

end
end SectionConjecture.LogBound
