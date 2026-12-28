import SectionConjecture.LogBound.SeedEstimates.CentralRead
import SectionConjecture.LogBound.SeedEstimates.WindowSource
import SectionConjecture.LogBound.SeedCategory

/-!
# Active and dormant flags through the central arrows

For #2721, trmark 7–31. Compare the same rational restriction on the
specialized active input and on the Hodge flag, in the prescribed
Betti coordinates. At a complex point the central diagram is evaluated
one operation at a time. Its generic value is the generated flag.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open FlagInterpolation (push pull push_mul push_pair pairTape)
open SeedCategory (sp_plus)
open Transport Function

attribute [local instance] Clarity.holds

namespace CentralPlan

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
    {ok : Inputs P} {D : Subtype P} {I : Type} [DecidableEq I] [Fintype I]
    {X : Panel 2 D.1 I} {F : ModuleFlag K I} {s : LivePlan ok D}

/-- Evaluate each Laurent leaf before specializing, then apply exactly
the given central arrows. -/
def evaluate (h : CentralPlan ok D X F s) {L : Type} [Field L]
    (φ : D.1.A →+* L) : ModuleFlag L I := by
  induction h with
  | @sp _ _ _ _ U => exact (U L φ).sp
  | plus _ _ l r => exact l.plus r
  | map f _ _ ih => exact ih.map (f.dR.map φ)
  | comap f _ _ ih => exact ih.comap (f.dR.map φ)

theorem generic (h : CentralPlan ok D X F s) : h.evaluate D.1.val = F := by
  induction h with
  | sp => rfl
  | plus _ _ l r => exact congrArg₂ ModuleFlag.plus l r
  | map f _ _ ih => exact congrArg (ModuleFlag.map (f.dR.map D.1.val)) ih
  | comap f _ _ ih => exact congrArg (ModuleFlag.comap (f.dR.map D.1.val)) ih

/-- The dormant input at the original mark is its Hodge flag. -/
theorem dormant (h : CentralPlan ok D X F s) (q : EmbeddingReturn D.1) :
    h.read.Carries (s.root.shot q).M.F (q.shot X).M.F := by
  induction h with
  | sp => exact RationalRead.carries_start _
  | plus _ _ l r => exact l.join r
  | @map _ _ _ _ _ _ X Y _ _ f epi _ ih =>
    have rank : Surjective f.β.mulVec := (f.dR_surj D.1.val).mpr epi
    have e : ModuleFlag.map (f.β.map (algebraMap ℚ ℂ)) (q.shot X).M.F =
        (q.shot Y).M.F := funext fun j =>
      (f.morph q.y).triple.strictF_surj (X.fiber q.y).opposed (Y.fiber q.y).opposed
        ((surjective_mulVec_map_iff ..).mpr rank) j
    exact e ▸ ih.after f.β
  | @comap _ _ _ _ _ _ X Y _ _ f mono _ ih =>
    have rank : Injective f.β.mulVec := (f.dR_inj D.1.val).mpr mono
    have e : ModuleFlag.comap (f.β.map (algebraMap ℚ ℂ)) (q.shot Y).M.F =
        (q.shot X).M.F := funext fun j =>
      (f.morph q.y).triple.strictF_inj (X.fiber q.y).opposed (Y.fiber q.y).opposed
        ((injective_mulVec_map_iff ..).mpr rank) j
    exact e ▸ ih.before f.β _ (minj_iff_leftInverse.mp rank).choose_spec

/-- Push the *specialized* active input through the same restriction
in Betti coordinates. The right side evaluates the post-specialization
maps at q.y. It makes no genericity assumption on the mark. -/
theorem active (h : CentralPlan ok D X F s) (q : EmbeddingReturn D.1) :
    h.read.Carries (push (s.root.shot q).P.val (s.root.flag ℂ (D.1.eval q.y)).sp)
      (push (X.P q.y).val (h.evaluate (D.1.eval q.y))) := by
  induction h with
  | sp => exact RationalRead.carries_start _
  | @plus I J _ _ _ _ X Y _ _ s t l r hl hr =>
    let φ := D.1.eval q.y
    have pair {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
        (A : GL I ℂ) (B : GL J ℂ) (U : ModuleFlag ℂ I) (V : ModuleFlag ℂ J) :
        push (glSum (A, B)).val (U.plus V) = (ModuleFlag.plus (push A.val U) (push B.val V)) :=
      push_pair (A := A.val) (B := B.val) (F := U) (G := V)
    change (l.read.join r.read).Carries
      (push (glSum ((s.root.shot q).P, (t.root.shot q).P)).val
        ((s.root.flag ℂ φ).plus (t.root.flag ℂ φ)).sp)
      (push (glSum (X.P q.y, Y.P q.y)).val ((l.evaluate φ).plus (r.evaluate φ)))
    rw [sp_plus, pair, pair]
    exact hl.join hr
  | @map _ _ _ _ _ _ X Y _ _ f _ l ih =>
    have eq : push (Y.P q.y).val ((l.evaluate (D.1.eval q.y)).map (f.dR.map (D.1.eval q.y))) =
        ModuleFlag.map (f.β.map (algebraMap ℚ ℂ))
          (push (X.P q.y).val (l.evaluate (D.1.eval q.y))) :=
      funext fun k => msq_glSub_map (f.comm q.y).symm _
    exact eq.symm ▸ ih.after f.β
  | @comap _ _ _ _ _ _ X Y _ _ f mono l ih =>
    have rank : Injective f.β.mulVec := (f.dR_inj D.1.val).mpr mono
    have eq : push (X.P q.y).val
        ((l.evaluate (D.1.eval q.y)).comap (f.dR.map (D.1.eval q.y))) =
        ModuleFlag.comap (f.β.map (algebraMap ℚ ℂ))
          (push (Y.P q.y).val (l.evaluate (D.1.eval q.y))) :=
      funext fun k => msq_glSub_comap (f.comm q.y).symm _
    exact eq.symm ▸ ih.before f.β _ (minj_iff_leftInverse.mp rank).choose_spec

open JointPlan.Centres

/-- Apply both comparisons to the very same nomination of the live table
before cold augmentation. Undo only its specified complex Betti change. -/
theorem at_window (h : CentralPlan ok D X F s) {ι : Type} [Finite ι]
    (π : MvPolynomial ι ℚ →+* D.1.A) (onto : Surjective π)
    (w : (s.table π onto).Window s.plan) (src : w.SourceGoal)
    {U V O : FI} {u t r : ℕ} (q : EmbeddingReturn D.1)
    (M : WireSide.Matrices s.root.n U V O u t r)
    (hm : w.Source q M) (z : WireSide.RawBlocks M) :
    h.read.Carries (push (w.b⁻¹).val z.activeMoving)
      (push (X.P q.y).val (h.evaluate (D.1.eval q.y))) ∧
    h.read.Carries (push (w.b⁻¹).val z.dormantMoving) (quiescent (q.shot X).H) := by
  obtain ⟨_, _, a, b, _⟩ := (src (s.exhibits π onto)).2.2 q M hm z
  have undo (g : GL s.root.n.α ℂ) (E V : ModuleFlag ℂ s.root.n) (e : E = push g.val V) :
      push (g⁻¹).val E = V := by
    rw [e, ← push_mul, Units.inv_mul, FlagInterpolation.push_one]
  have left := undo w.b z.activeMoving _ (a.trans (push_mul _ _ _))
  have right := undo w.b z.dormantMoving _ b
  have fin : h.read.Carries (quiescent (s.root.shot q).H) (quiescent (q.shot X).H) := by
    rw [PointComparison.H, PointComparison.H, quiescent_mu, quiescent_mu]
    exact h.dormant q
  exact ⟨left.symm ▸ h.active q, right.symm ▸ fin⟩

end CentralPlan
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
