import SectionConjecture.LogBound.JointPlan.Centres.ScalarCuts
import SectionConjecture.LogBound.JointPlan.Centres.EliminateP

/-!
# Truncation of the copied scalar contribution

All of the Lie variables and endpoint coordinates come from the same
centre. In particular the copies can be cut to lower order before or
after substitution, with no compatibility needed of the abelian logarithms.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres

open Equations.Jet

variable {S : MarkedWires.Shape} {h d R : ℕ} {H : Ranks.Hodge h d R}
    {A : HodgeData S H} {arc : Bool} {i j : Fin R}
    (b : Location A arc) (τ : ℂˣ) (y : A.outputVariables.α → ℂˣ)
    (L : A.outputVariables.α → ℂ)
    (u : ∀ i : Fin R, (Ambient.Space ℂ A.outputVariables.α (i.val + 1))ˣ)

theorem Location.cut_evalRows (hij : i.val ≤ j.val)
    (t : Request h d → Ambient.Space ℂ (Fin h) (j.val + 1)) :
    Ambient.cut (Nat.succ_le_succ hij) ((b.relative j).evalRows t) =
      (b.relative i).evalRows (fun μ => Ambient.cut (Nat.succ_le_succ hij) (t μ)) := by
  change Ambient.cut (Nat.succ_le_succ hij)
    (∑ μ, (b.relative j).endpoint (t μ) * ∏ l, (b.relative j).lie l ^ μ.exp l) =
      ∑ μ : Request h d, (b.relative i).endpoint (Ambient.cut (Nat.succ_le_succ hij) (t μ)) *
        ∏ l, (b.relative i).lie l ^ μ.exp l
  simp only [map_sum, map_mul, map_prod, map_pow, b.cut_endpoint hij, b.cut_lie hij]

namespace Extension

local notation "E" => ofTorus b τ y L u

theorem ofTorus_cut_rowJets (hij : i.val ≤ j.val) (q : Param S h d R → ℂ) (μ : Request h d) :
    Ambient.cut (Nat.succ_le_succ hij) (rowJets E j q μ) = rowJets E i q μ := by
  change Ambient.cut (Nat.succ_le_succ hij) ((E).inputChange j
    (Ambient.taylor (j.val + 1) (E).endpoint (row (Param.D q) μ))) = _
  rw [ofTorus_cut_inputChange b τ y L u hij, Ambient.cut_taylor]
  rfl

theorem ofTorus_cut_outJet (hij : i.val ≤ j.val) (q : Param S h d R → ℂ) :
    Ambient.cut (Nat.succ_le_succ hij) (outJet E j q) = outJet E i q := by
  change Ambient.cut (Nat.succ_le_succ hij) ((E).outputChange j
    (Ambient.taylor (j.val + 1) (E).output (out A (Param.output q)))) = _
  rw [ofTorus_cut_outputChange b τ y L u hij, Ambient.cut_taylor]
  rfl

theorem ofTorus_cut_copiedRowJet (hij : i.val ≤ j.val)
    (hu : Ambient.cut (Nat.succ_le_succ hij) (u j).val = (u i).val)
    (q : Param S h d R → ℂ) :
    Ambient.cut (Nat.succ_le_succ hij) (copiedRowJet E j q) = copiedRowJet E i q := by
  change Ambient.cut (Nat.succ_le_succ hij)
    ((u j).val * A.pointMap j ((b.relative j).evalRows (rowJets E j q))) = _
  rw [map_mul, hu, A.cut_pointMap hij, b.cut_evalRows hij]
  have rows : (fun μ => Ambient.cut (Nat.succ_le_succ hij) (rowJets E j q μ)) =
      rowJets E i q := funext (ofTorus_cut_rowJets b τ y L u hij q)
  rw [rows]
  rfl

end Extension

end SectionConjecture.LogBound.JointPlan.Centres
