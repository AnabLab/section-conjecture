module

import all SectionConjecture.LogBound.MovingGates.ThinSteps
public import SectionConjecture.LogBound.MovingGates.Priced
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.VerticalDerivative
public import OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux.Analytic
public import OAI.NumberTheory.Transcendence.MatrixApprox.RankErr
import all OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.TaylorVariationProof

/-!
# Displacement on tracks through the full set of arguments

The evaluation uses all the coefficients, including passive complex
arguments. The rank constant is uniform over the parameter sets and
the label representations.

Generalizes MovingGates/ThinSteps.lean and applies the displacement
and rank estimates of openai/math, commit
25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0),
lean/OAI/NumberTheory/Transcendence/PeriodBounds/HodgeBounds/Jet/TaylorVariationProof.lean.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace SectionConjecture.LogBound.MovingGates

open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds VolumeComparison
open OAI.AlgebraicGeometry.ZilberPink.Transport Adapter
open Puiseux MarkedSystems Filter
open scoped Topology Matrix.Norms.L2Operator

variable {J R : Type} [Fintype J] [CommRing R] {σ : qbar →+* ℂ} {b : J → ℂ}

/-- Inside the polydisc with each coordinate hyperplane removed. -/
def Annular (b x : J → ℂ) := ∀ j, x j ≠ 0 ∧ ‖x j‖ < ‖b j‖

/-- Absolute convergence at the radius vector and throughout the punctured polydisc. -/
def Usable (σ : qbar →+* ℂ) (b : J → ℂ) (p : R →+* Puiseux J qbar) :=
  (∀ y, Absolute σ b (p y)) ∧
  ∀ x, Annular b x → ∀ y, Absolute σ x (p y)

private lemma trackFull {p : R →+* Puiseux J qbar} (hp : Usable σ b p)
    {γ : ℂ → J → ℂ} (an : AnalyticAt ℂ γ 0) (h : Annular b (γ 0)) :
    ∃ a : ℂ → R →+* ℂ, (∀ᶠ z in 𝓝 0, ∀ y, AnalyticAt ℂ (fun t => a t y) z) ∧
      ∀ᶠ z in 𝓝 0, ∀ y, a z y = eval σ (γ z) (p y) := by
  classical
  have good : ∀ᶠ z in 𝓝 0, Annular b (γ z) := by
    apply eventually_all.mpr
    intro j
    have H := (continuous_apply j).continuousAt.comp an.continuousAt
    exact (H.eventually_ne (h j).1).and (H.norm.eventually (gt_mem_nhds (h j).2))
  let m (z : ℂ) (hz : Annular b (γ z)) : R →+* ℂ :=
    (evalRingHom σ (γ z)).comp (p.codRestrict _ (hp.2 _ hz))
  let a (z : ℂ) := if hz : Annular b (γ z) then m z hz else m 0 h
  have eq : ∀ᶠ z in 𝓝 0, ∀ y, a z y = eval σ (γ z) (p y) := by
    filter_upwards [good] with z hz y
    rw [show a z = m z hz from dite_eq_left hz]
    rfl
  have hd : ∀ᶠ z in 𝓝 0, ∀ y, DifferentiableAt ℂ (fun t => eval σ (γ t) (p y)) z := by
    filter_upwards [Complex.analyticAt_iff_eventually_differentiableAt.mp an, good] with z az hz y
    exact ((hp.1 y).holomorphic (fun j => (hz j).2)
      (fun _ _ j hj => ((hz j).1 hj).elim)).comp z az
  refine ⟨a, ?_, eq⟩
  filter_upwards [eventually_eventually_nhds.mpr hd,
    eventually_eventually_nhds.mpr eq] with z hz ez y
  exact (Complex.analyticAt_iff_eventually_differentiableAt.mpr
    (hz.mono fun _ h' => h' y)).congr (ez.mono fun _ he => (he y).symm)

variable {A G : Type} [CommRing A] [Algebra ℚ A] [Algebra.Smooth ℚ A]
  [Group G] [Fintype G] {C : PuncturedLineData A} {F : Torsor C.B G}

open scoped Matrix

/-- Simultaneously for arbitrary finite sets of variables and fixed or varying
complex arguments. The radius vector b supplies a witness for convergence. -/
theorem clip_full {fr : Jet.Diagonal F} (laws : fr.Laws) :
    ∃ L : ℕ, ∀ {J : Type} [Fintype J] {b : J → ℂ}
      (σ : qbar →+* ℂ) {p q : F →+* Puiseux J qbar},
      Usable σ b p → Usable σ b q →
      (∀ a, p (Jet.origin C F a) = q (Jet.origin C F a)) →
      ∀ {X : Type} [Fintype X] [DecidableEq X] (ρ : G →* Equiv.Perm X)
        (D m : ℕ) (γ : ℂ → J → ℂ), AnalyticAt ℂ γ 0 → Annular b (γ 0) →
        let T := fun z => evalM σ (γ z) (Jet.step C F fr.kit HahnSeries.C ρ p q true D m)
        AnalyticAt ℂ T 0 ∧ ∀ (t : ℕ) (z : ℂ),
          (∑ i ∈ Finset.Icc 1 t, z^i • tcoeff T 0 i).rank ≤ L * (1+t) * Fintype.card X := by
  obtain ⟨L, thin⟩ := Jet.Thin.of_prerequisites C F fr.kit
  refine ⟨L, ?_⟩
  intro J _ b σ p q hp hq same X _ _ ρ D m γ an wet
  obtain ⟨a, ha, ea⟩ := trackFull hp an wet
  obtain ⟨d, hd, ed⟩ := trackFull hq an wet
  obtain ⟨c, hc⟩ := pointAt σ (a := fun y => (a y).comp (Jet.origin C F))
    (ha.mono fun _ h x => h _)
  have good : ∀ᶠ z in 𝓝 0, Annular b (γ z) := by
    apply eventually_all.mpr
    intro j
    have H := (continuous_apply j).continuousAt.comp an.continuousAt
    exact (H.eventually_ne (wet j).1).and (H.norm.eventually (gt_mem_nhds (wet j).2))
  have eq : (fun z => evalM σ (γ z) (Jet.step C F fr.kit HahnSeries.C ρ p q true D m))
      =ᶠ[𝓝 0] fun z => Jet.step C F fr.kit σ ρ (a z) (d z) true D m := by
    filter_upwards [ea, ed, good] with z h₁ h₂ hz
    let U := absoluteRing σ (γ z)
    let ι := HahnSeries.C.codRestrict U (fun _ => absolute_C _)
    let p' := p.codRestrict U (hp.2 _ hz)
    let q' := q.codRestrict U (hq.2 _ hz)
    let r := Jet.step C F fr.kit ι ρ p' q' true D m
    have hx : r.map U.subtype = Jet.step C F fr.kit HahnSeries.C ρ p q true D m := Jet.step_map ..
    have ec : (evalRingHom σ (γ z)).comp ι = σ := RingHom.ext fun _ => eval_C _
    have ep : (evalRingHom σ (γ z)).comp p' = a z := RingHom.ext fun y => (h₁ y).symm
    have eq' : (evalRingHom σ (γ z)).comp q' = d z := RingHom.ext fun y => (h₂ y).symm
    rw [← hx]
    change (Jet.step C F fr.kit ι ρ p' q' true D m).map (evalRingHom σ (γ z)) = _
    rw [Jet.step_map, ec, ep, eq']
  have line : ∀ᶠ z in 𝓝 0, Jet.LinesUp C F c true σ (a z) ∧
      (∀ x, a z (Jet.origin C F x) = d z (Jet.origin C F x)) := by
    filter_upwards [hc, ea, ed] with z h h₁ h₂
    refine ⟨fun x hx => h x (hx rfl), fun x => ?_⟩
    rw [h₁, h₂, same]
  have useAt (t : ℕ) := (thin c (laws.ready c) σ ρ D m t (a 0) (d 0)).choose_spec.2 a d
    ha.self_of_nhds hd.self_of_nhds rfl rfl line
  refine ⟨(useAt 0).1.congr eq.symm, ?_⟩
  intro t z
  simp_rw [tcoeff_congr eq]
  exact (useAt t).2.2 z

open Real MatrixApprox Jet.Clear

/-- Uniform displacement at a bounded analytic step. The scale S is real
and the result is simultaneous in the rank of the label set and in d. -/
theorem thin_disk_loss {s α r : ℝ} (hs : 0 < s) (ha : 0 < α) (hr : 0 < r)
    (L : ℕ) (H K : ℝ) :
    ∃ δ > 0, ∀ᶠ S : ℝ in atTop, ∀ (d : ℕ), α * S ≤ d →
      ∀ {X : Type} [Fintype X] [DecidableEq X]
        (f : (Bool → ℂ) → Matrix (X × Fin d) (X × Fin d) ℂ)
        (u v : Bool → ℂ), dist u v ≤ δ →
        (∀ (γ : ℂ → Bool → ℂ) (z : ℂ), AnalyticAt ℂ γ z → dist (γ z) u ≤ r →
          AnalyticAt ℂ (f ∘ γ) z ∧ ‖f (γ z)‖ ≤ exp (H*S)) →
        (∀ γ : ℂ → Bool → ℂ, γ 0 = u → AnalyticAt ℂ γ 0 →
          ∀ t : ℕ, ∀ z : ℂ, (∑ i ∈ Finset.Icc 1 t, z^i • tcoeff (f ∘ γ) 0 i).rank ≤
            L * (1+t) * Fintype.card X) →
        ∃ E, RankErr s (f v - f u) E ∧ ‖E‖ ≤ exp (-K*S) := by
  obtain ⟨J,hJ,ht⟩ := fraction hs ha L H K
  refine ⟨r * exp (-J), by positivity, ?_⟩
  filter_upwards [ht] with S h d hd X _ _ f u v hu hf hc
  obtain ⟨t,ht,he⟩ := h
  refine (line_loss f hJ hu hf t ?_).mono le_rfl he
  intro γ hγ an z
  have h₁ := (Nat.cast_le (α := ℝ)).mpr (hc γ hγ an t z)
  rw [Fintype.card_prod, Fintype.card_fin]
  push_cast at h₁ ⊢
  refine h₁.trans ?_
  rw [mul_comm (Fintype.card X : ℝ), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (ht.trans (mul_le_mul_of_nonneg_left hd hs.le)) (Nat.cast_nonneg _)

end SectionConjecture.LogBound.MovingGates
