import SectionConjecture.Phase2.AllHigh.AxIrreducible
import SectionConjecture.LogBound.Extension.Models
import OAI.NumberTheory.Transcendence.Geo.An.Eval
import OAI.NumberTheory.Transcendence.MixedTate.AV.XExponential
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! # The complex logarithm of a disk in an abelian variety -/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory Filter SAV
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open scoped Topology

namespace SectionConjecture.Phase2.AllHigh

open AV
open LogBound.Vertical (model points)

local notation "complexBase" => LogBound.Vertical.base ℂ ℂ

private theorem complexPoint_val {P : AbVar ℂ} (x : P.Point ℂ) :
    (points P ℂ x).val = schemePt x := rfl

private theorem complexPoint_zero_val (P : AbVar ℂ) :
    (0 : (model P).pt complexBase).val = schemePt (0 : P.Point ℂ) :=
  (congrArg (fun x : (model P).pt complexBase => x.val) (map_zero (points P ℂ)).symm).trans
    (complexPoint_val (0 : P.Point ℂ))

private theorem schemePt_support {P : AbVar ℂ} (x : P.Point ℂ) :
    (schemePt x).support = image x :=
  congrArg (Additive.toMul x).left (Subsingleton.elim (α := PrimeSpectrum ℂ) _ _)

private def tangentPointEquiv {X S : Scheme.{0}} (f : X ⟶ S)
    {x y : X.pt ℂ} (h : x = y) : f.Tangent x ≃ₗ[ℂ] f.Tangent y := by
  subst y
  exact LinearEquiv.refl _ _

private theorem tangentPointEquiv_raw {X S : Scheme.{0}} (f : X ⟶ S)
    {x y : X.pt ℂ} (h : x = y) (v : f.Tangent x) (b : X.Raw) :
    (tangentPointEquiv f h v).raw b = v.raw b := by
  subst y
  rfl

/-- The Lie algebra used for the complex exponential is the tangent space at the
origin of the original abelian variety. -/
def complexLieEquiv (P : AbVar ℂ) : (model P).Lie complexBase ≃ₗ[ℂ] LieC P :=
  (AGp.Lie.tanEquiv (model P) complexBase).trans
    (tangentPointEquiv P.sch.hom (complexPoint_zero_val P))

/-- Reading a raw function agrees under the two presentations of the Lie algebra. -/
theorem complexLieEquiv_raw {P : AbVar ℂ} (v : (model P).Lie complexBase)
    (b : P.sch.left.Raw) : (complexLieEquiv P v).raw b = v.tan.raw b :=
  tangentPointEquiv_raw P.sch.hom (complexPoint_zero_val P) v.tan b

/-- Evaluating a regular germ at the origin differentiates a translated exponential
curve by reading the corresponding algebraic tangent vector. -/
theorem hasDerivAt_exp_raw_sub {P : AbVar ℂ} {u : ℂ → (model P).Lie complexBase}
    {d : (model P).Lie complexBase} {z : ℂ} (h : HasDerivAt u d z)
    (b : P.sch.left.Raw) (hb : P.sch.left.RegAt (image (0 : P.Point ℂ)) b) :
    HasDerivAt (fun t => ((model P).exp complexBase (u t - u z)).val.eval b)
      ((complexLieEquiv P d).raw b) z := by
  have hsupport : (0 : (model P).pt complexBase).val.support = image (0 : P.Point ℂ) :=
    (congrArg (fun x : P.sch.left.pt ℂ => x.support) (complexPoint_zero_val P)).trans
      (schemePt_support (0 : P.Point ℂ))
  have hreg : (model P).alg.X.RegAt (0 : (model P).pt complexBase).val.support b :=
    hsupport.symm ▸ hb
  have he := (AGp.isExponential (model P) complexBase).deriv 0 b hreg
  simp only [zero_add] at he
  have hd := he.comp_hasDerivAt_of_eq z (h.sub_const (u z)) (sub_self (u z)).symm
  have heval : AGp.derivRaw (0 : (model P).pt complexBase) b d = (complexLieEquiv P d).raw b := by
    calc
      _ = AGp.Lie.eval (model P) complexBase b d :=
        LinearMap.congr_fun (AGp.derivRaw_zero b) d
      _ = d.tan.raw b := rfl
      _ = _ := (complexLieEquiv_raw d b).symm
  change HasDerivAt (fun t => ((model P).exp complexBase (u t - u z)).val.eval b)
    (AGp.derivRaw (0 : (model P).pt complexBase) b d) z at hd
  exact heval ▸ hd

/-- The raw regular-function tests for a logarithmic disk make it holomorphic as
a disk in the analytic point space. -/
theorem IsLogDisk.holAt_points {P : AbVar ℂ} {r : ℝ} {a : ℂ → P.Point ℂ}
    {v : ℂ → LieC P} (hd : IsLogDisk r a v) {z : ℂ} (hz : z ∈ Metric.ball 0 r) :
    HolAt (fun t => points P ℂ (a t)) z := by
  apply AGp.regAt_pt_iff.mpr
  apply Scheme.pt.regAt_iff.mpr
  have hsupport (t : ℂ) : (points P ℂ (a t)).val.support = image (a t) :=
    (congrArg (fun x : P.sch.left.pt ℂ => x.support) (complexPoint_val (a t))).trans
      (schemePt_support (a t))
  filter_upwards [Metric.isOpen_ball.mem_nhds hz] with y hy
  have hcont : ContinuousAt (fun t => image (a t)) y :=
    hd.2.2.2.1.continuousAt (Metric.isOpen_ball.mem_nhds hy)
  have hcont' : ContinuousAt (fun t => (points P ℂ (a t)).val.support) y :=
    (funext hsupport).symm ▸ hcont
  refine ⟨hcont', fun b hb => ?_⟩
  apply holAt_of_analyticAt
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  have hreg : P.sch.left.RegAt (image (a y)) b := hsupport y ▸ hb
  filter_upwards [Metric.isOpen_ball.mem_nhds hy, hcont.tendsto.eventually hreg.eventually]
    with t ht htreg
  exact hd.differentiableAt_eval ht htreg

/-- A logarithmic disk lifts on a smaller disk to the Lie algebra of the complex
abelian variety. The ordinary derivative of this lift is the prescribed
logarithmic derivative. -/
theorem IsLogDisk.exists_local_log {P : AbVar ℂ} {r : ℝ} {a : ℂ → P.Point ℂ}
    {v : ℂ → LieC P} (hd : IsLogDisk r a v) :
    ∃ ρ > 0, ρ ≤ r ∧ ∃ u : ℂ → (model P).Lie complexBase, u 0 = 0 ∧
      ∀ z ∈ Metric.ball (0 : ℂ) ρ,
        (model P).exp complexBase (u z) = points P ℂ (a z) ∧
          HasDerivAt u ((complexLieEquiv P).symm (v z)) z := by
  let e := (model P).exp complexBase
  let p (z : ℂ) := points P ℂ (a z)
  have hp0 : p 0 = 0 := by simp [p, hd.2.1]
  have he0 : e 0 = 0 := map_zero e
  obtain ⟨l, hl, hleft, hright⟩ := (AGp.isExponential (model P) complexBase).iso.exists_inverse
  have hl0 : l 0 = 0 := by
    have h := hleft.self_of_nhds
    simpa only [Function.comp_apply, id_eq, map_zero] using h
  let u := l ∘ p
  have hu0 : u 0 = 0 := by change l (p 0) = _; rw [hp0, hl0]
  have hp : HolAt p 0 := hd.holAt_points (Metric.mem_ball_self hd.1)
  have hl' : HolAt l (p 0) := by simpa only [hp0, map_zero] using hl
  have hu : HolAt u 0 := hl'.comp hp
  have hc : Tendsto p (𝓝 0) (𝓝 (e 0)) := by
    simpa only [hp0, he0] using hp.continuousAt.tendsto
  have hE : ∀ᶠ z in 𝓝 (0 : ℂ), e (u z) = p z := hc.eventually hright
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hE.and hu.eventually)
  let ρ := min δ r
  have hr : ρ ≤ r := min_le_right _ _
  have hδr : ρ ≤ δ := min_le_left _ _
  have heq (z : ℂ) (hz : z ∈ Metric.ball 0 ρ) : e (u z) = p z :=
    (hball z (Metric.ball_subset_ball hδr hz)).1
  refine ⟨ρ, lt_min hδ hd.1, hr, u, hu0, fun z hz => ⟨heq z hz, ?_⟩⟩
  have hud := (hball z (Metric.ball_subset_ball hδr hz)).2.analyticAt.differentiableAt.hasDerivAt
  have hvec : complexLieEquiv P (deriv u z) = v z := by
    apply Scheme.Hom.Tangent.ext_regAt
    intro b hb
    have hb' : P.sch.left.RegAt (image (0 : P.Point ℂ)) b := by
      simpa only [schemePt_support] using hb
    have hf := hasDerivAt_exp_raw_sub hud b hb'
    have hevent : (fun t => (schemePt (a t - a z)).eval b) =ᶠ[𝓝 z]
        (fun t => (e (u t - u z)).val.eval b) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hz] with t ht
      change ((points P ℂ (a t - a z)).val.eval b) = _
      apply congrArg (fun x : (model P).pt complexBase => x.val.eval b)
      calc
        _ = p t - p z := map_sub (points P ℂ) _ _
        _ = e (u t) - e (u z) := congrArg₂ (· - ·) (heq t ht).symm (heq z hz).symm
        _ = _ := (map_sub e _ _).symm
    exact (hf.congr_of_eventuallyEq hevent).unique (hd.2.2.2.2 z (Metric.ball_subset_ball hr hz) b hb')
  have heqDer : deriv u z = (complexLieEquiv P).symm (v z) :=
    (complexLieEquiv P).injective (hvec.trans ((complexLieEquiv P).apply_symm_apply _).symm)
  exact heqDer ▸ hud

end SectionConjecture.Phase2.AllHigh
