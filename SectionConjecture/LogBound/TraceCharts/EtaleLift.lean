import OAI.NumberTheory.Transcendence.Curves.Cover.Analytic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Algebra.Polynomial.Eval.Degree

/-!
# Holomorphic lifts of base points through étale maps

Let `T` be an étale `P`-algebra, `p w : P →+* ℂ` a family of points of `P` varying
holomorphically with `w ∈ σ → ℂ`, and `b₀` a point of `T` above `p w₀`. Then near `w₀` there is
exactly one continuous family of points of `T` above `p` through `b₀`, and it is holomorphic
(`exists_lift`). No finiteness is needed: restriction of complex points along an étale map is
a holomorphic local isomorphism (`Sol.holIsoAt_restrict`). So continuous families above the
same points on a connected set agree once they agree at one point (`eqOn_of_isPreconnected`).

This lifts the base points of a moving chart (`exists_movingLift`): for an étale
`R[X]`-algebra `T` with a section `ev : T →+* R` over `X = 0` and a holomorphic family `x z`
of points of `R`, there are holomorphic points `a (z, s)` of `T` above `(x z, s)` which are
`(x z).comp ev` at `s = 0`. Here `(z, s)` is written `w : Option κ → ℂ`, with `s = w none`.
-/

noncomputable section

open Filter Topology OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

namespace SectionConjecture.LogBound.TraceCharts.EtaleLift

variable {σ : Type} [Fintype σ] {P T : Type} [CommRing P] [CommRing T] [Algebra P T]

/-- A ring homomorphism to `ℂ` as a complex point over `ℤ`. -/
private def point {A : Type} [CommRing A] (q : A →+* ℂ) : Sol (algebraMap ℤ ℂ) A :=
  ⟨q, fun _ => by simp⟩

private theorem continuousAt_point {Y : Type} [TopologicalSpace Y] {A : Type} [CommRing A]
    {v : Y → A →+* ℂ} {y₀ : Y} (hv : ∀ a, ContinuousAt (fun y => v y a) y₀) :
    ContinuousAt (fun y => point (v y)) y₀ :=
  Sol.isEmbedding.continuousAt_iff.mpr (continuousAt_pi.mpr hv)

variable [Algebra.Etale P T]

/-- **Holomorphic lift through an étale map.** A holomorphic family `p` of points of `P` and a
point `b₀` of `T` above `p w₀` give a family `b` of points of `T` through `b₀`, above `p` and
holomorphic near `w₀`; every continuous family above `p` (along any continuous
reparametrization `e`) through `b₀` agrees with it near the base point. -/
theorem exists_lift {p : (σ → ℂ) → P →+* ℂ} {w₀ : σ → ℂ}
    (hp : ∀ᶠ w in 𝓝 w₀, ∀ x, AnalyticAt ℂ (fun w => p w x) w)
    (b₀ : T →+* ℂ) (hb₀ : ∀ x, b₀ (algebraMap P T x) = p w₀ x) :
    ∃ b : (σ → ℂ) → T →+* ℂ, b w₀ = b₀ ∧
      (∀ᶠ w in 𝓝 w₀, (∀ x, b w (algebraMap P T x) = p w x) ∧
        ∀ a, AnalyticAt ℂ (fun w => b w a) w) ∧
      ∀ {Y : Type} [TopologicalSpace Y] (e : Y → σ → ℂ) (v : Y → T →+* ℂ) (y₀ : Y),
        ContinuousAt e y₀ → e y₀ = w₀ → (∀ a, ContinuousAt (fun y => v y a) y₀) →
        v y₀ = b₀ → (∀ᶠ y in 𝓝 y₀, ∀ x, v y (algebraMap P T x) = p (e y) x) →
        ∀ᶠ y in 𝓝 y₀, v y = b (e y) := by
  let G : (σ → ℂ) → Sol (algebraMap ℤ ℂ) P := fun w => point (p w)
  have hG : HolAt G w₀ :=
    Sol.regAt_iff.mpr (hp.mono fun w hw x => holAt_iff.mpr (hw x))
  have h₀ : Sol.restrict P (point b₀) = G w₀ := Sol.ext hb₀
  obtain ⟨_, ⟨g, hg, hgr, hrg⟩⟩ := Sol.holIsoAt_restrict P (point b₀)
  rw [h₀] at hg hrg
  have hgb : g (G w₀) = point b₀ := by
    simpa [h₀] using hgr.self_of_nhds
  refine ⟨fun w => (g (G w)).toRingHom, congrArg Sol.toRingHom hgb, ?_, ?_⟩
  · have hc := hG.continuousAt.tendsto
    filter_upwards [hc.eventually hrg, (hg.comp hG).eventually] with w hw hgw
    refine ⟨fun x => DFunLike.congr_fun hw x, fun a => ?_⟩
    exact ((Sol.regAt_apply _ a).comp hgw).analyticAt
  · intro Y _ e v y₀ he hey hv hvy hvp
    have hpt : ContinuousAt (fun y => point (v y)) y₀ := continuousAt_point hv
    have hq : ∀ᶠ q in 𝓝 (point (v y₀)), g (Sol.restrict P q) = q := by
      rw [hvy]
      exact hgr.mono fun q hq => hq
    have hgr' : ∀ᶠ y in 𝓝 y₀, g (Sol.restrict P (point (v y))) = point (v y) :=
      hpt.tendsto.eventually hq
    filter_upwards [hgr', hvp] with y hy hy'
    have hr : Sol.restrict P (point (v y)) = G (e y) := Sol.ext hy'
    rw [hr] at hy
    exact (congrArg Sol.toRingHom hy).symm

/-- **Uniqueness on connected sets.** Two continuous families of points of `T` on a
preconnected set, above the same points of `P`, agree everywhere once they agree at one point:
restriction of points along an étale map is a local homeomorphism. -/
theorem eqOn_of_isPreconnected {Y : Type} [TopologicalSpace Y] {s : Set Y}
    (hs : IsPreconnected s) {v v' : Y → T →+* ℂ} (hv : ∀ a, ContinuousOn (fun y => v y a) s)
    (hv' : ∀ a, ContinuousOn (fun y => v' y a) s)
    (hsame : ∀ y ∈ s, ∀ x, v y (algebraMap P T x) = v' y (algebraMap P T x)) {y₀ : Y}
    (hy₀ : y₀ ∈ s) (h₀ : v y₀ = v' y₀) : Set.EqOn v v' s := by
  have inj : IsLocallyInjective (Sol.restrict P (ι := algebraMap ℤ ℂ) (B := T)) :=
    HolImmersion.isLocallyInjective fun q => (Sol.holIsoAt_restrict P q).holImmersionAt
  have hc : ContinuousOn (fun y => point (v y)) s :=
    Sol.isEmbedding.continuousOn_iff.mpr (continuousOn_pi.mpr hv)
  have hc' : ContinuousOn (fun y => point (v' y)) s :=
    Sol.isEmbedding.continuousOn_iff.mpr (continuousOn_pi.mpr hv')
  have h := (T2Space.isSeparatedMap _).eqOn_of_comp_eqOn inj hs hc hc'
    (fun y hy => Sol.ext (hsame y hy)) hy₀ (congrArg point h₀)
  exact fun y hy => congrArg Sol.toRingHom (h hy)

/-! ### Moving charts -/

open Polynomial

variable {κ : Type} [Fintype κ] {R : Type} [CommRing R]

/-- The point of `R[X]` with coefficients at `x (w ∘ some)` and `X = w none`. -/
def movingBase (x : (κ → ℂ) → R →+* ℂ) (w : Option κ → ℂ) : R[X] →+* ℂ :=
  eval₂RingHom (x fun k => w (some k)) (w none)

/-- The parameter `(z, s)` as a point of `Option κ → ℂ`. -/
def extend (z : κ → ℂ) (s : ℂ) : Option κ → ℂ := fun o => o.elim s z

omit [Fintype κ] in
theorem continuous_extend (s : ℂ) : Continuous fun z : κ → ℂ => extend z s :=
  continuous_pi fun o => by cases o <;> simp [extend] <;> fun_prop

/-- The moving base point is holomorphic where `x` is. -/
theorem analyticAt_movingBase {x : (κ → ℂ) → R →+* ℂ} {w : Option κ → ℂ}
    (hx : ∀ r, AnalyticAt ℂ (fun z => x z r) fun k => w (some k)) (f : R[X]) :
    AnalyticAt ℂ (fun w => movingBase x w f) w := by
  have hres : AnalyticAt ℂ (fun w : Option κ → ℂ => fun k => w (some k)) w :=
    (ContinuousLinearMap.pi fun k =>
      ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Option κ => ℂ) (some k)).analyticAt w
  have hnone : AnalyticAt ℂ (fun w : Option κ → ℂ => w none) w :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Option κ => ℂ) none).analyticAt w
  simp only [movingBase, coe_eval₂RingHom, eval₂_eq_sum_range]
  refine Finset.analyticAt_fun_sum _ fun i _ => ?_
  exact ((hx _).comp hres).mul (hnone.pow i)

variable [Algebra R[X] T] [Algebra.Etale R[X] T]

/-- **Points of a moving chart.** For an étale `R[X]`-algebra `T` with a section `ev` over
`X = 0` and a holomorphic family `x` of points of `R`, the points `(x z).comp ev` of `T` over
`(x z, 0)` extend to a holomorphic family `a` over `movingBase x`, near `(z₀, 0)`; it is the
only continuous family above `movingBase x` through `(x z₀).comp ev`. -/
theorem exists_movingLift (ev : T →+* R) (hev : ev.comp (algebraMap R[X] T) = evalRingHom 0)
    {x : (κ → ℂ) → R →+* ℂ} {z₀ : κ → ℂ}
    (hx : ∀ᶠ z in 𝓝 z₀, ∀ r, AnalyticAt ℂ (fun z => x z r) z) :
    ∃ a : (Option κ → ℂ) → T →+* ℂ,
      (∀ᶠ w in 𝓝 (extend z₀ 0), (∀ f, a w (algebraMap R[X] T f) = movingBase x w f) ∧
        ∀ t, AnalyticAt ℂ (fun w => a w t) w) ∧
      (∀ᶠ z in 𝓝 z₀, a (extend z 0) = (x z).comp ev) ∧
      ∀ {Y : Type} [TopologicalSpace Y] (e : Y → Option κ → ℂ) (v : Y → T →+* ℂ) (y₀ : Y),
        ContinuousAt e y₀ → e y₀ = extend z₀ 0 → (∀ t, ContinuousAt (fun y => v y t) y₀) →
        v y₀ = (x z₀).comp ev →
        (∀ᶠ y in 𝓝 y₀, ∀ f, v y (algebraMap R[X] T f) = movingBase x (e y) f) →
        ∀ᶠ y in 𝓝 y₀, v y = a (e y) := by
  have hres : Continuous fun w : Option κ → ℂ => fun k => w (some k) :=
    continuous_pi fun k => continuous_apply (some k)
  have hp : ∀ᶠ w in 𝓝 (extend z₀ 0), ∀ f, AnalyticAt ℂ (fun w => movingBase x w f) w :=
    ((hres.tendsto (extend z₀ 0)).eventually (eventually_eventually_nhds.mpr hx)).mono
      fun w hw f => analyticAt_movingBase (hw.self_of_nhds) f
  have hev' : ∀ (z : κ → ℂ) (f : R[X]),
      (x z).comp ev (algebraMap R[X] T f) = movingBase x (extend z 0) f := by
    intro z f
    have h := congrArg (x z) (DFunLike.congr_fun hev f)
    simp only [RingHom.comp_apply, coe_evalRingHom] at h
    simp only [RingHom.comp_apply, h, movingBase, extend, coe_eval₂RingHom, Option.elim]
    rw [← coeff_zero_eq_eval_zero, eval₂_at_zero]
  obtain ⟨a, -, ha, hu⟩ := exists_lift hp ((x z₀).comp ev) (hev' z₀)
  refine ⟨a, ha, ?_, fun e v y₀ he hey hv hvy hvp => hu e v y₀ he hey hv hvy hvp⟩
  refine (hu (fun z => extend z 0) (fun z => (x z).comp ev) z₀
    (continuous_extend 0).continuousAt rfl (fun t => ?_) rfl
    (.of_forall fun z f => hev' z f)).mono fun z hz => hz.symm
  exact (hx.self_of_nhds (ev t)).continuousAt

end SectionConjecture.LogBound.TraceCharts.EtaleLift
