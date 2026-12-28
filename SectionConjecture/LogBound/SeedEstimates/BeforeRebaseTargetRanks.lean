import SectionConjecture.LogBound.SeedEstimates.TargetRankOpen
import SectionConjecture.LogBound.PeriodFlags.JetCoordinateCuts

/-!
# Simultaneous target ranks before a change of Betti coordinates

Impose all the preliminary coordinate cuts on the original de Rham
families. A single principal open works for every subsequent identity
on the de Rham coordinates whose new periods preserve the cuts.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Transport JointPlan.Centres Matrix Module
open PeriodFlags (jetCut jetTest jetTest_ker)
open FlagInterpolation (push)

attribute [local instance] Clarity.holds

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
    {ok : Inputs P} {D : Subtype P} {s : LivePlan ok D} {h d R : ℕ}
    {Y : Panel 2 D.1 (PeriodFlags.Ix h d R)} {F : ModuleFlag K (PeriodFlags.Ix h d R)}

namespace CentralPlan

abbrev TargetRanksAt (p : CentralPlan ok D Y F s) (e : D.1.A) : Prop :=
  ∀ v w : EmbeddingReturn D.1, D.1.eval v.y e ≠ 0 → D.1.eval w.y e ≠ 0 →
    ∀ (m : Preliminary) (r : ℤ),
    finrank ℂ (push (Y.P v.y).val (p.evaluate (D.1.eval v.y)) r ⊓ jetCut h d R m :
      Submodule ℂ (PeriodFlags.Ix h d R → ℂ)) =
    finrank ℂ (push (Y.P w.y).val (p.evaluate (D.1.eval w.y)) r ⊓ jetCut h d R m :
      Submodule ℂ (PeriodFlags.Ix h d R → ℂ)) ∧
    finrank ℂ (quiescent (v.shot Y).H r ⊓ jetCut h d R m :
      Submodule ℂ (PeriodFlags.Ix h d R → ℂ)) =
    finrank ℂ (quiescent (w.shot Y).H r ⊓ jetCut h d R m :
      Submodule ℂ (PeriodFlags.Ix h d R → ℂ))

set_option maxHeartbeats 400000 in
theorem before_rebase_target_ranks (p : CentralPlan ok D Y F s) (charts : s.ReturnCharts) :
    ∃ e : D.1.A, e ≠ 0 ∧
      ∀ {X : Panel 2 D.1 (PeriodFlags.Ix h d R)} (f : X.Map Y), f.dR = 1 →
      ∀ q : CentralPlan ok D X F s,
        (∀ φ : D.1.A →+* ℂ, q.evaluate φ = p.evaluate φ) →
        (∀ m z, ∀ x ∈ jetCut h d R m, (X.P z).val *ᵥ x ∈ jetCut h d R m) →
        q.TargetRanksAt e := by
  classical
  let modes : Finset Preliminary := {.full, .constant, .zero, .scalar}
  have all (m : Preliminary) : m ∈ modes := by cases m <;> simp [modes]
  choose t ht dim using fun m : Preliminary => p.target_ranks_before_map charts
    (jetTest D.1.A h d R m) (jetCut h d R m)
    (fun z => jetTest_ker (h := h) (d := d) (R := R) (D.1.eval z) m)
  refine ⟨∏ m ∈ modes, t m, Finset.prod_ne_zero_iff.mpr (fun m _ => ht m), ?_⟩
  intro X f hd q ev stable v w hv hw m r
  rw [map_prod, Finset.prod_ne_zero_iff] at hv hw
  exact dim m f hd q ev (stable m) v w (hv m (all m)) (hw m (all m)) r

end CentralPlan
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
