import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.Degeneration
import OAI.AlgebraicGeometry.ZilberPink.Tangent.Pullback

/-!
# Shortening a marked ray

Follow the supplied lift while shortening the ray. The whole
reparametrization is a family in the sense of tangential transport,
so a system in the open has trivial transport along this change.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.CurveAnchor

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection
open scoped unitInterval

variable {D U : Hall} {e : Edge D.A U.A} {x y : D.Pt}
    (a : MarkedRay U e x.toRingHom) (b : MarkedRay U e y.toRingHom)

/-- Stop a marked ray at any positive time. -/
def cut (r : I) (hr : 0 < r) : MarkedRay U e x.toRingHom where
  ray := ⟨fun i => a.ray.point (r*i), fun i => a.ray.z (r*i)⟩
  lift i := a.lift (r*i)
  cont := a.cont.comp (continuous_const.mul continuous_id).continuousOn
    (fun _ hi => mul_pos hr hi)
  loc i hi := a.loc _ (mul_pos hr hi)
  runs := {
    start := by simp [a.runs.start]
    finish := a.loc _ (mul_pos hr zero_lt_one)
    cont := a.runs.cont.comp (continuous_const.mul continuous_id)
    arg := a.runs.arg.comp (continuous_const.mul continuous_id).continuousOn (fun _ hi => hi)
    exp _ hi := a.runs.exp _ hi
  }

private lemma cut_family {ρ : I → I} (h : Continuous ρ) (hp : ∀ i, 0 < ρ i) :
    e.Family (fun i => (cut a (ρ i) (hp i)).ray) :=
  let k := (h.comp continuous_fst).mul (continuous_snd (X := I))
  ⟨a.runs.cont.comp k, a.runs.arg.comp k.continuousOn (fun _ hi => hi)⟩

variable [Current] {p : ℕ} [Fact p.Prime] {n : Type} [Fintype n] [DecidableEq n]
    (V : ArithmeticSystem p U n)

/-- The removed part of a ray contributes identity transport in
its given marking. -/
theorem tr_cut (r : I) (hr : 0 < r) :
    V.tr _ _ (a.up (cut a r hr) (.refl _)) = 1 := by
  let ρ (i : I) := σ (σ r * i)
  have h : Continuous ρ := unitInterval.continuous_symm.comp (continuous_const.mul continuous_id)
  have hp (i) : 0 < ρ i :=
    hr.trans_le (unitInterval.le_symm_comm.mpr unitInterval.mul_le_left)
  have h0 : ρ 0 = 1 := by simp [ρ]
  have h1 : ρ 1 = r := by simp [ρ]
  let q : Path (a.lift 1) ((cut a r hr).lift 1) :=
    ⟨⟨fun i => a.lift (ρ i * 1),
      a.cont.comp_continuous (h.mul continuous_const) (fun i => mul_pos (hp i) zero_lt_one)⟩,
      by simp [h0], by simp [h1, cut]⟩
  have t := e.up_hall_sail a.runs (cut a r hr).runs (.refl x) (q.map U.loc.continuous)
    (fun i => (cut a (ρ i) (hp i)).ray)
    (by simp [cut, h0]) (by simp [cut, h1])
    (fun i => (cut a (ρ i) (hp i)).runs) (cut_family a h hp)
  erw [D.sail_refl] at t
  unfold MarkedRay.up
  erw [t]
  exact V.tr_sail _ _ ⟦q⟧

/-- The transport on an arbitrary route may be tested with both
endpoints shortened independently. -/
theorem tr_cuts (r s : I) (hr : 0 < r) (hs : 0 < s) (q : D.Route x y) :
    V.tr _ _ (a.up b q) = V.tr _ _ ((cut a r hr).up (cut b s hs) q) := by
  have ha := tr_cut a V r hr
  have hb := tr_cut b V s hs
  unfold MarkedRay.up at *
  have j := e.up_trans a.runs b.runs (cut b s hs).runs q (.refl _)
  have k := e.up_trans a.runs (cut a r hr).runs (cut b s hs).runs (.refl _) q
  erw [Site.FPath.trans_refl] at j
  erw [Site.FPath.refl_trans] at k
  have h := congrArg (V.tr (a.lift 1) ((cut b s hs).lift 1)) (j.symm.trans k)
  erw [V.tr_trans _ (b.lift 1) _, V.tr_trans _ ((cut a r hr).lift 1) _, ha, hb, mul_one, one_mul] at h
  exact h

end SectionConjecture.LogBound.CurveAnchor
