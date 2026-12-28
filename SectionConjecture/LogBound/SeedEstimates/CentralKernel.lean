import SectionConjecture.LogBound.SeedEstimates.RankOpen
import SectionConjecture.LogBound.SeedEstimates.ReadKernel
import SectionConjecture.LogBound.SeedEstimates.RouteRead
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.TemperedBases
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.CompatibleMapsResults
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.HorizontalFlags
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.SystemMaps

/-!
# Constancy of the forgotten dimensions at the central arrows

Use strictness of the Hodge arrows at every return. For the active
tape shrink the desk only at the image arrows, to keep the two
dimensions in the rank-nullity calculation constant.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Transport Function Module
open FlagInterpolation (push push_pair finrank_push)

attribute [local instance] Clarity.holds HorizontalClosure.holds

theorem RationalRead.same_after {W I J : Type} [Fintype W] [Fintype I] [Fintype J]
    {a : RationalRead W I} (f : Matrix J I ℚ) {A B : ModuleFlag ℂ W}
    {T T' : ModuleFlag ℂ I} {U U' : ModuleFlag ℂ J}
    (ha : a.Carries A T) (hb : a.Carries B T')
    (ha' : (a.after f).Carries A U) (hb' : (a.after f).Carries B U') (r : ℤ)
    (hk : finrank ℂ (a.nullStep A r) = finrank ℂ (a.nullStep B r))
    (ht : finrank ℂ (T r) = finrank ℂ (T' r)) (hu : finrank ℂ (U r) = finrank ℂ (U' r)) :
    finrank ℂ ((a.after f).nullStep A r) = finrank ℂ ((a.after f).nullStep B r) := by
  have e := RationalRead.dim_after f ha ha' r
  rw [hu, ht, hk, ← RationalRead.dim_after f hb hb' r] at e
  exact Nat.add_left_cancel e

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
    {ok : Inputs P} {D : Subtype P} {I J : Type} [DecidableEq I] [Fintype I]
    [DecidableEq J] [Fintype J] {X : Panel 2 D.1 I} {Y : Panel 2 D.1 J}
    {F : ModuleFlag K I} {G : ModuleFlag K J} {s : LivePlan ok D}

def LivePlan.activeAtMark (s : LivePlan ok D) (v : EmbeddingReturn D.1) : ModuleFlag ℂ s.root.n :=
  push (s.root.shot v).P.val (s.root.flag ℂ (D.1.eval v.y)).sp

theorem LivePlan.join_activeAtMark (s t : LivePlan ok D) (v : EmbeddingReturn D.1) :
    (s.join t).activeAtMark v = (s.activeAtMark v).plus (t.activeAtMark v) := by
  let φ := D.1.eval v.y
  change push (glSum ((s.root.shot v).P, (t.root.shot v).P)).val
    ((s.root.flag ℂ φ).plus (t.root.flag ℂ φ)).sp = _
  rw [SeedCategory.sp_plus]
  exact push_pair (A := (s.root.shot v).P.val) (B := (t.root.shot v).P.val)
    (F := (s.root.flag ℂ φ).sp) (G := (t.root.flag ℂ φ).sp)

namespace CentralPlan

theorem null_comap (f : X.Map Y) (mono : Injective (f.dR.map D.1.val).mulVec)
    (l : CentralPlan ok D Y G s) (A : ModuleFlag ℂ s.root.n) (r : ℤ) :
    (CentralPlan.comap f mono l).read.nullStep A r = l.read.nullStep A r :=
  l.read.null_before f.β _ (minj_iff_leftInverse.mp ((f.dR_inj D.1.val).mpr mono)).choose_spec A r

set_option maxHeartbeats 400000 in
theorem dormant_null (p : CentralPlan ok D X F s) (h : p.source.Sound) :
    X.Sound ∧ ∀ (v w : EmbeddingReturn D.1) (r : ℤ),
      finrank ℂ (p.read.nullStep (s.root.shot v).M.F r) =
      finrank ℂ (p.read.nullStep (s.root.shot w).M.F r) := by
  induction p with
  | sp =>
    refine ⟨h, fun _ _ _ => ?_⟩
    simp only [read]
    apply congrArg (fun V : Submodule ℂ (_ → ℂ) => finrank ℂ V)
    exact (RationalRead.null_start _ _).trans (RationalRead.null_start _ _).symm
  | @plus _ _ _ _ _ _ _ _ _ _ s t l q hl hq =>
    obtain ⟨a, ha⟩ := hl (Panel.Sound.epi (Panel.Map.fst l.source q.source)
      msurj_matFst h)
    obtain ⟨b, hb⟩ := hq (Panel.Sound.epi (Panel.Map.snd l.source q.source)
      msurj_matSnd h)
    refine ⟨a.sum b, fun v w r => ?_⟩
    exact (l.read.null_join q.read (s.root.shot v).M.F (t.root.shot v).M.F r).trans
      ((congrArg₂ (· + ·) (ha v w r) (hb v w r)).trans
        (l.read.null_join q.read (s.root.shot w).M.F (t.root.shot w).M.F r).symm)
  | comap f mono l ih =>
    obtain ⟨a, ha⟩ := ih h
    refine ⟨Panel.Sound.mono f ((f.dR_inj D.1.val).mpr mono) a, fun v w r => ?_⟩
    rw [null_comap, null_comap, ha v w r]
  | map f epi l ih =>
    obtain ⟨a, ha⟩ := ih h
    have b := Panel.Sound.epi f ((f.dR_surj D.1.val).mpr epi) a
    refine ⟨b, fun v w r => ?_⟩
    exact RationalRead.same_after f.β (l.dormant v) (l.dormant w)
      ((CentralPlan.map f epi l).dormant v) ((CentralPlan.map f epi l).dormant w) r
      (ha v w r) (a.rank_F r v.y w.y) (b.rank_F r v.y w.y)

set_option maxHeartbeats 400000 in
theorem active_null_open (p : CentralPlan ok D X F s)
    (h : ∀ u ∈ s.plan.inputs, u.seed.OnChart) :
    ∃ e : D.1.A, D.1.val e ≠ 0 ∧ ∀ (v w : EmbeddingReturn D.1),
      D.1.eval v.y e ≠ 0 → D.1.eval w.y e ≠ 0 → ∀ r,
        finrank ℂ (p.read.nullStep (s.activeAtMark v) r) =
        finrank ℂ (p.read.nullStep (s.activeAtMark w) r) := by
  induction p with
  | sp =>
    refine ⟨1, by simp, fun _ _ _ _ _ => ?_⟩
    simp only [read]
    apply congrArg (fun V : Submodule ℂ (_ → ℂ) => finrank ℂ V)
    exact (RationalRead.null_start _ _).trans (RationalRead.null_start _ _).symm
  | @plus _ _ _ _ _ _ _ _ _ _ s t l q hl hq =>
    change ∀ u ∈ s.plan.inputs ++ t.plan.inputs, u.seed.OnChart at h
    obtain ⟨x, hx, a⟩ := hl (fun u hu => h u (List.mem_append_left _ hu))
    obtain ⟨y, hy, b⟩ := hq (fun u hu => h u (List.mem_append_right _ hu))
    refine ⟨x * y, by rw [map_mul]; exact mul_ne_zero hx hy, fun v w hv hw r => ?_⟩
    rw [map_mul, mul_ne_zero_iff] at hv hw
    rw [LivePlan.join_activeAtMark, LivePlan.join_activeAtMark]
    change finrank ℂ ((l.read.join q.read).nullStep _ _) =
      finrank ℂ ((l.read.join q.read).nullStep _ _)
    rw [RationalRead.null_join, RationalRead.null_join, a v w hv.1 hw.1, b v w hv.2 hw.2]
  | comap f mono l ih =>
    obtain ⟨e, he, a⟩ := ih h
    refine ⟨e, he, fun v w hv hw r => ?_⟩
    rw [null_comap, null_comap, a v w hv hw r]
  | @map _ _ _ _ _ _ X Y _ _ f epi l ih =>
    obtain ⟨x, hx, a⟩ := ih h
    obtain ⟨y, hy, b⟩ := l.evaluate_rank_open h
    obtain ⟨z, hz, c⟩ := (CentralPlan.map f epi l).evaluate_rank_open h
    refine ⟨x * (y * z), by simp only [map_mul]; exact mul_ne_zero hx (mul_ne_zero hy hz),
      fun v w hv hw r => ?_⟩
    simp only [map_mul, mul_ne_zero_iff] at hv hw
    refine RationalRead.same_after f.β (l.active v) (l.active w)
      ((CentralPlan.map f epi l).active v) ((CentralPlan.map f epi l).active w) r
      (a v w hv.1 hw.1 r) ?_ ?_
    · rw [finrank_push (X.P v.y).isUnit, finrank_push (X.P w.y).isUnit]
      exact (b _ hv.2.1 r).trans (b _ hw.2.1 r).symm
    · rw [finrank_push (Y.P v.y).isUnit, finrank_push (Y.P w.y).isUnit]
      exact (c _ hv.2.2 r).trans (c _ hw.2.2 r).symm

end CentralPlan
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
