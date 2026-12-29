import SectionConjecture.Phase2.AllHigh.AxLog

/-! # Exponential disks and local logarithms on complex abelian varieties -/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory Filter SAV
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open scoped Topology

namespace SectionConjecture.Phase2.AllHigh

open AV
open LogBound.Vertical (model points)

local notation "complexBase" => LogBound.Vertical.base ℂ ℂ

private theorem analyticPoint_support {P : AbVar ℂ} (a : P.Point ℂ) :
    (points P ℂ a).val.support = image a :=
  congrArg (Additive.toMul a).left (Subsingleton.elim (α := PrimeSpectrum ℂ) _ _)

private theorem eval_sub_of_exp {P : AbVar ℂ} {a b : P.Point ℂ}
    {u w : (model P).Lie complexBase}
    (ha : (model P).exp complexBase u = points P ℂ a)
    (hb : (model P).exp complexBase w = points P ℂ b) (f : P.sch.left.Raw) :
    (schemePt (a - b)).eval f = ((model P).exp complexBase (u - w)).val.eval f := by
  change (points P ℂ (a - b)).val.eval f = _
  apply congrArg (fun x : (model P).pt complexBase => x.val.eval f)
  rw [map_sub, ← ha, ← hb, map_sub]

/-- The exponential sends a disk in the Lie algebra to a disk with the prescribed
logarithmic derivative on the original abelian variety. -/
theorem IsLogDisk.of_exp {P : AbVar ℂ} {r : ℝ} (hr : 0 < r)
    {u d : ℂ → (model P).Lie complexBase} (hu0 : u 0 = 0) (hd : d 0 ≠ 0)
    (h : ∀ z ∈ Metric.ball (0 : ℂ) r, HasDerivAt u (d z) z) :
    IsLogDisk r (fun z => (points P ℂ).symm ((model P).exp complexBase (u z)))
      (fun z => complexLieEquiv P (d z)) := by
  let e := (model P).exp complexBase
  let a (z : ℂ) := (points P ℂ).symm (e (u z))
  change IsLogDisk r a (fun z => complexLieEquiv P (d z))
  have he (z : ℂ) : e (u z) = points P ℂ (a z) := ((points P ℂ).apply_symm_apply _).symm
  refine ⟨hr, ?_, ?_, ?_, ?_⟩
  · change (points P ℂ).symm (e (u 0)) = 0
    rw [hu0, map_zero, map_zero]
  · intro hn
    exact hd ((complexLieEquiv P).injective (hn.trans (map_zero _).symm))
  · intro z hz
    have hcont : ContinuousAt (fun t => (e (u t)).val.support) z :=
      (Scheme.pt.continuous_support.comp AGp.continuous_val).continuousAt.comp
        (((AGp.isExponential (model P) complexBase).isoAt (u z)).holAt.continuousAt.comp
          (h z hz).continuousAt)
    have heq : (fun t => (e (u t)).val.support) = fun t => image (a t) := by
      funext t
      exact (congrArg (fun x : (model P).pt complexBase => x.val.support) (he t)).trans
        (analyticPoint_support (a t))
    have hcont' : ContinuousAt (fun t => image (a t)) z := heq ▸ hcont
    exact hcont'.continuousWithinAt
  · intro z hz b hb
    exact (hasDerivAt_exp_raw_sub (h z hz) b hb).congr_of_eventuallyEq
      (.of_forall fun t => eval_sub_of_exp (he t) (he z) b)

section VectorDomain

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

private theorem fderiv_exp_raw_sub {P : AbVar ℂ} {p : X → (model P).Lie complexBase}
    {q : X → P.Point ℂ} {t : X} (hp : AnalyticAt ℂ p t)
    (he : ∀ᶠ y in 𝓝 t, (model P).exp complexBase (p y) = points P ℂ (q y))
    (b : P.sch.left.Raw) (hb : P.sch.left.RegAt (image (0 : P.Point ℂ)) b) (u : X) :
    fderiv ℂ (fun y => (schemePt (q y - q t)).eval b) t u =
      (complexLieEquiv P (fderiv ℂ p t u)).raw b := by
  have hsupport : (0 : (model P).pt complexBase).val.support = image (0 : P.Point ℂ) :=
    (congrArg (fun a : (model P).pt complexBase => a.val.support)
      (map_zero (points P ℂ)).symm).trans (analyticPoint_support (0 : P.Point ℂ))
  have hreg : (model P).alg.X.RegAt (0 : (model P).pt complexBase).val.support b :=
    hsupport.symm ▸ hb
  let L : (model P).Lie complexBase →L[ℂ] ℂ :=
    (AGp.derivRaw (0 : (model P).pt complexBase) b).toContinuousLinearMap
  have hexp : HasFDerivAt (fun y => ((model P).exp complexBase y).val.eval b) L (p t - p t) := by
    simpa only [zero_add, sub_self] using (AGp.isExponential (model P) complexBase).deriv 0 b hreg
  have hc := hexp.comp t (hp.differentiableAt.hasFDerivAt.sub_const (p t))
  have hs : (fun y => (schemePt (q y - q t)).eval b) =ᶠ[𝓝 t]
      (fun y => ((model P).exp complexBase (p y - p t)).val.eval b) :=
    he.mono fun _ hy => eval_sub_of_exp hy he.self_of_nhds b
  have hder := (hc.congr_of_eventuallyEq hs).fderiv
  let v := fderiv ℂ p t u
  calc
    _ = L v := congrArg (fun f : X →L[ℂ] ℂ => f u) hder
    _ = AGp.Lie.eval (model P) complexBase b v := by
      change AGp.derivRaw (0 : (model P).pt complexBase) b v = _
      exact LinearMap.congr_fun (AGp.derivRaw_zero b) v
    _ = v.tan.raw b := rfl
    _ = _ := (complexLieEquiv_raw v b).symm

variable [NormedSpace ℝ X] [Plots X] [IsHolModel X] [FiniteDimensional ℂ X]

/-- A holomorphic map to an abelian variety sending `x` to the origin has a local
logarithm. Its Fréchet derivative recovers the derivatives of all regular functions
at the origin along the translated map. -/
theorem exists_local_log_of_holAt {P : AbVar ℂ} {q : X → P.Point ℂ} {x : X}
    (hq0 : q x = 0) (hq : HolAt (fun t => points P ℂ (q t)) x) :
    ∃ p : X → (model P).Lie complexBase, AnalyticAt ℂ p x ∧ p x = 0 ∧
      ∀ᶠ t in 𝓝 x, (model P).exp complexBase (p t) = points P ℂ (q t) ∧
        ∀ (b : P.sch.left.Raw), P.sch.left.RegAt (image (0 : P.Point ℂ)) b → ∀ u : X,
          fderiv ℂ (fun y => (schemePt (q y - q t)).eval b) t u =
            (complexLieEquiv P (fderiv ℂ p t u)).raw b := by
  let e := (model P).exp complexBase
  let a (t : X) := points P ℂ (q t)
  have ha0 : a x = 0 := by simp [a, hq0]
  have he0 : e 0 = 0 := map_zero e
  obtain ⟨l, hl, hleft, hright⟩ := (AGp.isExponential (model P) complexBase).iso.exists_inverse
  have hl0 : l 0 = 0 := by
    have h := hleft.self_of_nhds
    simpa only [Function.comp_apply, id_eq, map_zero] using h
  let p := l ∘ a
  have hp0 : p x = 0 := by change l (a x) = _; rw [ha0, hl0]
  have hl' : HolAt l (a x) := by simpa only [ha0, map_zero] using hl
  have hp : AnalyticAt ℂ p x := (hl'.comp hq).analyticAt
  have hc : Tendsto a (𝓝 x) (𝓝 (e 0)) := by
    rw [he0, ← ha0]
    exact hq.continuousAt.tendsto
  have he : ∀ᶠ t in 𝓝 x, e (p t) = a t := hc.eventually hright
  refine ⟨p, hp, hp0, ?_⟩
  filter_upwards [hp.eventually_analyticAt, he.eventually_nhds] with t ht heq
  exact ⟨heq.self_of_nhds, fun b hb u => fderiv_exp_raw_sub ht heq b hb u⟩

end VectorDomain

end SectionConjecture.Phase2.AllHigh
