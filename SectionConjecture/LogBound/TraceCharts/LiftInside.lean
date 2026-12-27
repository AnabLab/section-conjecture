import SectionConjecture.LogBound.TraceCharts.LiftDisc
import SectionConjecture.LogBound.TraceCharts.EtaleLift

/-!
# Analytic continuation of the section on a prescribed disc

Trmark 453–464. A bound on every regular function gives compactness
of the closed set of solutions. Over the open parameter disc require
strict inequalities only on the finitely many functions defining it.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts.EtaleLift

open Filter Topology OAI.NumberTheory.Transcendence Analytic Polynomial

variable {R T : Type} [CommRing R] [CommRing T]

private theorem compact_sol (K : Set (Sol (algebraMap ℤ ℂ) T)) (hc : IsClosed K)
    (hb : ∀ a, ∃ B : ℝ, ∀ y ∈ K, ‖y a‖ ≤ B) : IsCompact K := by
  rw [isCompact_iff_ultrafilter_le_nhds]
  intro u hu
  have lim (a : T) : ∃ z : ℂ, Tendsto (fun q => q a) (u : Filter (Sol (algebraMap ℤ ℂ) T)) (𝓝 z) := by
    obtain ⟨B, h⟩ := hb a
    have he : ↑(u.map fun q => q a) ≤ 𝓟 (Metric.closedBall (0 : ℂ) B) := by
      apply le_principal_iff.mpr
      change ∀ᶠ q in (u : Filter (Sol (algebraMap ℤ ℂ) T)), dist (q a) 0 ≤ B
      filter_upwards [le_principal_iff.mp hu] with q hq
      rw [dist_zero_right]
      exact h q hq
    obtain ⟨z, -, hz⟩ := (isCompact_closedBall ..).ultrafilter_le_nhds _ he
    exact ⟨z, hz⟩
  choose z hz using lim
  let q : Sol (algebraMap ℤ ℂ) T :=
    { toFun := z
      map_add' := fun a b => tendsto_nhds_unique_of_eventuallyEq (hz _) ((hz a).add (hz b))
        (.of_forall fun p => map_add p _ _)
      map_mul' := fun a b => tendsto_nhds_unique_of_eventuallyEq (hz _) ((hz a).mul (hz b))
        (.of_forall fun p => map_mul p _ _)
      map_zero' := tendsto_nhds_unique_of_eventuallyEq (hz _) tendsto_const_nhds
        (.of_forall fun p => map_zero p)
      map_one' := tendsto_nhds_unique_of_eventuallyEq (hz _) tendsto_const_nhds
        (.of_forall fun p => map_one p)
      commutes' := fun _ => tendsto_nhds_unique_of_eventuallyEq (hz _) tendsto_const_nhds
        (.of_forall fun p => p.commutes _) }
  have hq : Tendsto id (u : Filter _) (𝓝 q) :=
    Sol.isEmbedding.tendsto_nhds_iff.mpr (tendsto_pi_nhds.mpr hz)
  exact ⟨q, hc.mem_of_tendsto hq (le_principal_iff.mp hu), tendsto_id'.mp hq⟩

variable [Algebra R[X] T]

/-- A point over the argument x inside the closed bounds on the chosen
regular functions. -/
def Inside (ev : T →+* R) (U : Finset T) (x : R →+* ℂ) (y : T →+* ℂ) : Prop :=
  ‖y (algebraMap R[X] T X)‖ ≤ 1 ∧
  (∀ t, y (algebraMap R[X] T t) = eval₂ x (y (algebraMap R[X] T X)) t) ∧
  ∀ t ∈ U, ‖y t - x (ev t)‖ ≤ 1 / 2

private def param (x : R →+* ℂ) (z : ℂ) : Sol (algebraMap ℤ ℂ) R[X] :=
  ⟨eval₂RingHom x z, fun _ => by simp⟩

private theorem hol_param (x : R →+* ℂ) (z : ℂ) : HolAt (param x) z := by
  refine Sol.regAt_iff.mpr (.of_forall fun _ a => holAt_iff.mpr ?_)
  change AnalyticAt ℂ (fun w => eval₂ x w a) _
  simp only [eval₂_eq_sum_range]
  exact Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul (analyticAt_id.pow i)

/-- A bounded set of solutions which is open over the inner disc
admits an analytic branch through the prescribed point. -/
theorem lift_inside [Algebra.Etale R[X] T] (ev : T →+* R)
    (he : ev.comp (algebraMap R[X] T) = evalRingHom 0)
    (U : Finset T) (x : R →+* ℂ) {ρ : ℝ} (hρ : 0 < ρ) (hu : ρ ≤ 1)
    (hb : ∀ a, ∃ B : ℝ, ∀ y, Inside ev U x y → ‖y a‖ ≤ B)
    (hi : ∀ y, Inside ev U x y → ‖y (algebraMap R[X] T X)‖ < ρ →
      ∀ t ∈ U, ‖y t - x (ev t)‖ < 1 / 2) :
    ∃ b : ℂ → T →+* ℂ, b 0 = x.comp ev ∧
      ∀ s : ℂ, ‖s‖ < ρ → Inside ev U x (b s) ∧
        (∀ t, b s (algebraMap R[X] T t) = eval₂ x s t) ∧
        ∀ t, AnalyticAt ℂ (fun z => b z t) s := by
  let π (y : Sol (algebraMap ℤ ℂ) T) := y (algebraMap R[X] T X)
  let K := {y : Sol (algebraMap ℤ ℂ) T | Inside ev U x y.toRingHom}
  have hπ : Continuous π := Sol.continuous_apply _
  have hp : Continuous (param x) := continuous_iff_continuousAt.mpr fun z =>
    (hol_param x z).continuousAt
  have hc : IsCompact K := by
    apply compact_sol
    · change IsClosed {y : Sol (algebraMap ℤ ℂ) T | ‖π y‖ ≤ 1 ∧
        (∀ t, y (algebraMap R[X] T t) = param x (π y) t) ∧
        ∀ t ∈ U, ‖y t - x (ev t)‖ ≤ 1 / 2}
      simp only [Set.ofPred_and, Set.ofPred_forall]
      refine (isClosed_le hπ.norm continuous_const).inter (IsClosed.inter
        (isClosed_iInter fun t => ?_) (isClosed_iInter fun t => isClosed_iInter fun _ => ?_))
      · exact isClosed_eq (Sol.continuous_apply _) ((Sol.continuous_apply _).comp (hp.comp hπ))
      · exact isClosed_le ((Sol.continuous_apply _).sub continuous_const).norm continuous_const
    · intro a
      obtain ⟨B, hB⟩ := hb a
      exact ⟨B, fun y hy => hB y.toRingHom hy⟩
  let y₀ : Sol (algebraMap ℤ ℂ) T := ⟨x.comp ev, fun _ => by simp⟩
  have h₀ (a : R[X]) : y₀ (algebraMap R[X] T a) = x (eval 0 a) :=
    congrArg x (RingHom.congr_fun he a)
  have h0 : π y₀ = 0 := by simp [π, h₀]
  have hy : y₀ ∈ K := by
    change ‖π y₀‖ ≤ 1 ∧ (∀ a, y₀ (algebraMap R[X] T a) = eval₂ x (π y₀) a) ∧ _
    rw [h0]
    refine ⟨by simp, fun a => ?_, fun t _ => by simp [y₀]⟩
    rw [h₀, ← eval₂_at_apply, map_zero]
  have hinter (y) (hy : y ∈ K) (h : ‖π y‖ < ρ) :
      ∀ᶠ w in 𝓝 y, Sol.restrict R[X] w = param x (π w) → w ∈ K := by
    have he' : ∀ᶠ w in 𝓝 y, ∀ t ∈ U, ‖w t - x (ev t)‖ < 1 / 2 :=
      (eventually_all_finset _).mpr fun t ht =>
        (((Sol.continuous_apply t).sub continuous_const).norm.tendsto y).eventually
          (gt_mem_nhds (hi y.toRingHom hy h t ht))
    filter_upwards [he', (hπ.norm.tendsto y).eventually (gt_mem_nhds h)] with w hw hl eq
    exact ⟨hl.le.trans hu, fun t => DFunLike.congr_fun eq t, fun t ht => (hw t ht).le⟩
  have read (y : Sol (algebraMap ℤ ℂ) T) (z : ℂ) (h : Sol.restrict R[X] y = param x z) :
      π y = z := (DFunLike.congr_fun h X).trans (eval₂_X _ _)
  obtain ⟨b, hzero, h⟩ := lift_disc
    (HolIsoAt.isLocalHomeomorph (Sol.holIsoAt_restrict R[X])) hπ hp read hc
    (fun y hy => Sol.ext hy.2.1) hρ hinter hy h0
  refine ⟨fun s => (b s).toRingHom, congrArg Sol.toRingHom hzero, fun s hs => ?_⟩
  obtain ⟨hm, heq, hc'⟩ := h s hs
  refine ⟨hm, fun t => DFunLike.congr_fun heq t, fun t => ?_⟩
  have hol : HolAt b s := by
    apply ((Sol.holIsoAt_restrict R[X] _).holImmersionAt.regAt_comp_iff hc').mp
    apply (hol_param x s).congr
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hs)] with z hz
    exact (h z hz).2.1.symm
  exact ((Sol.regAt_apply _ t).comp hol).analyticAt

end SectionConjecture.LogBound.TraceCharts.EtaleLift
