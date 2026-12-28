import SectionConjecture.LogBound.JointPlan.Centres.CopiedCut
import SectionConjecture.LogBound.JointPlan.Centres.EffectCut
import SectionConjecture.LogBound.JointPlan.Centres.ScalarFrame
import SectionConjecture.LogBound.JointPlan.Centres.ScalarShear

/-!
# The active and dormant long scalar readings at an ordinary return

At the largest order choose an output correction for the duplicate,
equation and input columns. All lower orders see its truncation. The
resulting single change of basis works at every level, including the
steps above the jet range, where the other inputs have vanished.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres

open Equations.Jet
open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows
open OAI.AlgebraicGeometry.ZilberPink Nonstandard Grid ValuedLattice
open FlagInterpolation MarkedWires Restriction MeasuredFlags
open scoped Alphabet

variable {S : Shape} {h d R : ℕ} {H : Ranks.Hodge h d R}
    {A : HodgeData S H} {arc : Bool} {i j : Fin R}

namespace Extension

variable (b : Location A arc) (τ : ℂˣ) (y : A.outputVariables.α → ℂˣ)
    (L : A.outputVariables.α → ℂ)
    (u : ∀ i : Fin R, (Ambient.Space ℂ A.outputVariables.α (i.val + 1))ˣ)

local notation "E" => ofTorus b τ y L u

set_option maxHeartbeats 400000 in
theorem ofTorus_cut_scalar (hij : i.val ≤ j.val)
    (hu : Ambient.cut (Nat.succ_le_succ hij) (u j).val = (u i).val)
    (q : Param S h d R → ℂ) (hq : Param.P q = 0) :
    Ambient.cut (Nat.succ_le_succ hij) ((scalarStepMap E j + copiedRowJet E j) q) =
      (scalarStepMap E i + copiedRowJet E i) q := by
  rw [LinearMap.add_apply, LinearMap.add_apply, map_add,
    ofTorus_cut_copiedRowJet b τ y L u hij hu]
  refine congrArg (· + copiedRowJet E i q) ?_
  change Ambient.cut (Nat.succ_le_succ hij) (outJet E j q + (u j).val * A.includeJet j
    (b.effect j (Param.P q) (Param.I q) (Param.c q) (Param.x q) (Param.n q))) =
      outJet E i q + (u i).val * A.includeJet i
        (b.effect i (Param.P q) (Param.I q) (Param.c q) (Param.x q) (Param.n q))
  rw [hq, map_add, map_mul, hu, ofTorus_cut_outJet b τ y L u hij, b.cut_includeJet_effect_zero hij]

end Extension

namespace WireSide

variable {W I X O : FI}
    {B : HodgeData (systems W h d R I X O).shape H} (b : Location B arc)
    (τ : ℂˣ) (y : B.outputVariables.α → ℂˣ) (L : B.outputVariables.α → ℂ)
    (u : ∀ i : Fin R, (Ambient.Space ℂ B.outputVariables.α (i.val + 1))ˣ)

local notation "E" => Extension.ofTorus b τ y L u

set_option maxHeartbeats 400000 in
/-- Both scalar bases are chosen independently of the moving splitting.
The active comparison uses the moving equations only on the graph. -/
theorem scalar_frames
    (hu : ∀ (i j : Fin R) (hij : i.val ≤ j.val),
      Ambient.cut (Nat.succ_le_succ hij) (u j).val = (u i).val) :
    ∃ A G : BlockFrame (LongScalar (systems W h d R I X O)),
      (∀ k P D i t x n o, (E).movingActive k P D →
        (scalarVector (W := W) D i t x n o ∈ A.tape k ↔ (E).scalarActive k P D i t x n o)) ∧
      (∀ k D i t x n o, scalarVector (W := W) D i t x n o ∈ G.tape k ↔
        (E).scalarDormant k D i t x n o) := by
  obtain ⟨T, hT⟩ := exists_scalarShear E (by
    intro i j hij q hq eq
    have cut := Extension.ofTorus_cut_scalar b τ y L u (Nat.le_of_lt hij) (hu i j (Nat.le_of_lt hij)) q hq
    rw [eq, map_zero] at cut
    exact cut.symm)
  obtain ⟨A, ha⟩ := scalar_frame_of_equiv E T
  obtain ⟨G, hg⟩ := dormant_scalar_frame E
  refine ⟨A, G, ?_, hg⟩
  intro k P D i t x n o hm
  exact (ha k D i t x n o).trans (hT k P D i t x n o hm).symm

/-- The actual factorial multiplying germ has the required compatibility. -/
theorem factorial_scalar_frames (v l : B.outputVariables.α) :
    let ramp := fun i : Fin R => FactorialColumns.rampAt y v l R (i.val + 1)
    let F := Extension.ofTorus b τ y L ramp
    ∃ A G : BlockFrame (LongScalar (systems W h d R I X O)),
      (∀ k P D i t x n o, F.movingActive k P D →
        (scalarVector (W := W) D i t x n o ∈ A.tape k ↔ F.scalarActive k P D i t x n o)) ∧
      (∀ k D i t x n o, scalarVector (W := W) D i t x n o ∈ G.tape k ↔
        F.scalarDormant k D i t x n o) := by
  intro ramp F
  exact scalar_frames b τ y L ramp
    (fun _ _ hij => FactorialColumns.cut_rampAt (Nat.succ_le_succ hij) y v l R)

end WireSide
end SectionConjecture.LogBound.JointPlan.Centres
