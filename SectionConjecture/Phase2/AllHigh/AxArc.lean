import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates.Retract

/-!
# Analytic disks in fibres at maximal-rank points

For §3, `lem:ax-product` in *The Abelian Zilber–Pink Conjecture* (24 September 2026), a
local fibre of the logarithmic map contains a disk in any direction killed by its differential.
-/

set_option autoImplicit false

open Filter Module
open scoped Topology

namespace SectionConjecture.Phase2.AllHigh

/-- The rank of a continuous family of linear maps cannot decrease locally from its value at a
fixed point. -/
theorem eventually_finrank_range_le {X W E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {D : X → W →L[ℂ] E} {x : X} (hD : ContinuousAt D x) :
    ∀ᶠ y in 𝓝 x, finrank ℂ (D x).range ≤ finrank ℂ (D y).range := by
  let b := Module.finBasis ℂ (D x).range
  choose u hu using fun i => LinearMap.mem_range.mp (b i).2
  change ∀ i, D x (u i) = (b i : E) at hu
  have hlin : LinearIndependent ℂ fun i => D x (u i) := by
    rw [show (fun i => D x (u i)) = fun i => (b i : E) from funext hu]
    exact b.linearIndependent.map' (D x).range.subtype (Submodule.ker_subtype _)
  have hcont : ContinuousAt (fun y i => D y (u i)) x :=
    continuousAt_pi.mpr fun i => hD.clm_apply continuousAt_const
  filter_upwards [hcont.eventually hlin.eventually] with y hy
  let v (i) : (D y).range := ⟨D y (u i), ⟨u i, rfl⟩⟩
  have hv : LinearIndependent ℂ v := LinearIndependent.of_comp (D y).range.subtype hy
  simpa only [Fintype.card_fin] using hv.fintype_card_le_finrank

/-- At a locally maximal-rank point of `g ∘ p`, every vector in its differential kernel is the
velocity of an analytic disk in the local fibre. -/
theorem exists_analytic_disk_in_fiber {ι : Type} [Fintype ι] {V : Type*} {E : Type}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {x : ι → ℂ} {p : (ι → ℂ) → V} (hp : AnalyticAt ℂ p x)
    (g : V →L[ℂ] E)
    (hmax : ∀ᶠ y in 𝓝 x,
      finrank ℂ (fderiv ℂ (g ∘ p) y).range ≤ finrank ℂ (fderiv ℂ (g ∘ p) x).range)
    (u : ι → ℂ) (hgu : g (fderiv ℂ p x u) = 0) :
    ∃ c : ℂ → (ι → ℂ), c 0 = x ∧ AnalyticAt ℂ c 0 ∧ HasDerivAt c u 0 ∧
      ∀ᶠ t in 𝓝 0, g (p (c t)) = g (p x) := by
  let : CompleteSpace E := FiniteDimensional.complete ℂ E
  have hf : AnalyticAt ℂ (g ∘ p) x := (g.analyticAt (p x)).comp hp
  have hrank : ∀ᶠ y in 𝓝 x,
      finrank ℂ (fderiv ℂ (g ∘ p) y).range = finrank ℂ (fderiv ℂ (g ∘ p) x).range := by
    filter_upwards [hmax, eventually_finrank_range_le hf.fderiv.continuousAt] with y hle hge
    exact le_antisymm hle hge
  obtain ⟨l, hl, hlx, hfiber, -, htangent⟩ :=
    OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates.level_retract hf hrank
  have hu : fderiv ℂ (g ∘ p) x u = 0 := by
    rw [(g.hasFDerivAt.comp x hp.differentiableAt.hasFDerivAt).fderiv,
      ContinuousLinearMap.comp_apply, hgu]
  let line (t : ℂ) := x + t • u
  have hline₀ : line 0 = x := by simp [line]
  have hline : AnalyticAt ℂ line 0 := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have hline' : HasDerivAt line u 0 := by
    simpa only [line, id_eq, one_smul] using
      HasDerivAt.const_add x ((hasDerivAt_id (0 : ℂ)).smul_const u)
  have hcont : Tendsto line (𝓝 0) (𝓝 x) := by
    simpa only [hline₀] using hline.continuousAt.tendsto
  refine ⟨l ∘ line, ?_, ?_, ?_, hcont.eventually hfiber⟩
  · exact (congrArg l hline₀).trans hlx
  · exact (hline₀.symm ▸ hl).comp hline
  · simpa only [htangent u hu] using
      HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) hl.differentiableAt.hasFDerivAt hline' hline₀.symm

private theorem exists_analytic_disk_in_fiber_of_finiteDimensional {X V : Type*} {E : Type}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {x : X} {p : X → V} (hp : AnalyticAt ℂ p x)
    (g : V →L[ℂ] E)
    (hmax : ∀ᶠ y in 𝓝 x,
      finrank ℂ (fderiv ℂ (g ∘ p) y).range ≤ finrank ℂ (fderiv ℂ (g ∘ p) x).range)
    (u : X) (hgu : g (fderiv ℂ p x u) = 0) :
    ∃ c : ℂ → X, c 0 = x ∧ AnalyticAt ℂ c 0 ∧ HasDerivAt c u 0 ∧
      ∀ᶠ t in 𝓝 0, g (p (c t)) = g (p x) := by
  let e : X ≃L[ℂ] (Fin (finrank ℂ X) → ℂ) :=
    (Module.finBasis ℂ X).equivFun.toContinuousLinearEquiv
  let x' := e x
  let q := p ∘ e.symm
  have hx' : e.symm x' = x := e.symm_apply_apply x
  have hpx' : AnalyticAt ℂ p (e.symm x') := by rwa [hx']
  let : CompleteSpace E := FiniteDimensional.complete ℂ E
  have hf : AnalyticAt ℂ (g ∘ p) x := (g.analyticAt (p x)).comp hp
  have hf' : AnalyticAt ℂ (g ∘ p) (e.symm x') := by rwa [hx']
  have hq : AnalyticAt ℂ q x' := hpx'.comp (e.symm.toContinuousLinearMap.analyticAt x')
  have hto : Tendsto e.symm (𝓝 x') (𝓝 x) := by
    simpa only [hx'] using e.symm.continuous.tendsto x'
  have hrank (y : Fin (finrank ℂ X) → ℂ) (hy : AnalyticAt ℂ (g ∘ p) (e.symm y)) :
      finrank ℂ (fderiv ℂ (g ∘ q) y).range =
        finrank ℂ (fderiv ℂ (g ∘ p) (e.symm y)).range := by
    have hcomp :=
      (hy.differentiableAt.hasFDerivAt.comp y e.symm.toContinuousLinearMap.hasFDerivAt).fderiv
    change fderiv ℂ (g ∘ q) y = _ at hcomp
    rw [hcomp]
    change finrank ℂ (LinearMap.range ((fderiv ℂ (g ∘ p) (e.symm y)).toLinearMap.comp
      e.symm.toLinearEquiv.toLinearMap)) = _
    rw [LinearMap.range_comp, LinearMap.range_eq_top.mpr e.symm.surjective, Submodule.map_top]
  have hmax' : ∀ᶠ y in 𝓝 x',
      finrank ℂ (fderiv ℂ (g ∘ q) y).range ≤ finrank ℂ (fderiv ℂ (g ∘ q) x').range := by
    filter_upwards [hto.eventually hmax, hto.eventually hf.eventually_analyticAt] with y hy hya
    rw [hrank y hya, hrank x' hf', hx']
    exact hy
  have hgu' : g (fderiv ℂ q x' (e u)) = 0 := by
    rw [(hpx'.differentiableAt.hasFDerivAt.comp x' e.symm.toContinuousLinearMap.hasFDerivAt).fderiv,
      ContinuousLinearMap.comp_apply, hx']
    change g (fderiv ℂ p x (e.symm (e u))) = 0
    rwa [e.symm_apply_apply]
  obtain ⟨c, hc, hca, hcu, hfiber⟩ := exists_analytic_disk_in_fiber hq g hmax' (e u) hgu'
  refine ⟨e.symm ∘ c, (congrArg e.symm hc).trans hx',
    (e.symm.toContinuousLinearMap.analyticAt _).comp hca, ?_, ?_⟩
  · have hd := e.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0 : ℂ) hcu
    change HasDerivAt (e.symm ∘ c) (e.symm (e u)) 0 at hd
    rwa [e.symm_apply_apply] at hd
  · simpa only [Function.comp_apply, q, hx'] using hfiber

/-- At a point of locally maximal projected rank, a nonzero kernel vector in the tangent space
yields an analytic disk whose image has nonzero velocity at the centre. Its projected velocity
vanishes throughout the disk, as used in §3, `lem:ax-product`. -/
theorem exists_analytic_disk_tangent_kernel {X V F E : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup F] [Module ℂ F] [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    {x : X} {p : X → V} (hp : AnalyticAt ℂ p x)
    (D : V →ₗ[ℂ] F) (g : F →ₗ[ℂ] E) (T : X → Submodule ℂ F)
    (hT : ∀ᶠ y in 𝓝 x, LinearMap.range (D.comp (fderiv ℂ p y).toLinearMap) = T y)
    (hmax : ∀ᶠ y in 𝓝 x, finrank ℂ ((T y).map g) ≤ finrank ℂ ((T x).map g))
    (hnonzero : ∃ v ∈ T x, g v = 0 ∧ v ≠ 0) :
    ∃ (r : ℝ), 0 < r ∧ ∃ c : ℂ → X, c 0 = x ∧ ContinuousAt c 0 ∧
      ∃ d : ℂ → V, d 0 ≠ 0 ∧ ∀ z ∈ Metric.ball (0 : ℂ) r,
        HasDerivAt (p ∘ c) (d z) z ∧ g (D (d z)) = 0 := by
  let e := (Module.finBasis ℂ E).equivFun
  let G : V →L[ℂ] (Fin (finrank ℂ E) → ℂ) :=
    (e.toLinearMap.comp (g.comp D)).toContinuousLinearMap
  have hrank (y : X) (hy : AnalyticAt ℂ p y)
      (hyT : LinearMap.range (D.comp (fderiv ℂ p y).toLinearMap) = T y) :
      finrank ℂ (fderiv ℂ (G ∘ p) y).range = finrank ℂ ((T y).map g) := by
    rw [(G.hasFDerivAt.comp y hy.differentiableAt.hasFDerivAt).fderiv]
    change finrank ℂ (LinearMap.range (e.toLinearMap.comp
      (g.comp (D.comp (fderiv ℂ p y).toLinearMap)))) = _
    rw [LinearMap.range_comp, LinearMap.range_comp, hyT]
    exact (Submodule.equivMapOfInjective e.toLinearMap e.injective _).finrank_eq.symm
  have hmax' : ∀ᶠ y in 𝓝 x,
      finrank ℂ (fderiv ℂ (G ∘ p) y).range ≤ finrank ℂ (fderiv ℂ (G ∘ p) x).range := by
    filter_upwards [hmax, hT, hp.eventually_analyticAt] with y hy hyT hya
    rwa [hrank y hya hyT, hrank x hp hT.self_of_nhds]
  obtain ⟨v, hv, hgv, hv₀⟩ := hnonzero
  rw [← hT.self_of_nhds] at hv
  obtain ⟨u, hu⟩ := LinearMap.mem_range.mp hv
  change D (fderiv ℂ p x u) = v at hu
  have hGu : G (fderiv ℂ p x u) = 0 := by
    change e (g (D (fderiv ℂ p x u))) = 0
    rw [hu, hgv, map_zero]
  have hu₀ : fderiv ℂ p x u ≠ 0 := by
    intro h
    rw [h, map_zero] at hu
    exact hv₀ hu.symm
  obtain ⟨c, hc, hca, hcu, hconst⟩ := exists_analytic_disk_in_fiber_of_finiteDimensional
    hp G hmax' u hGu
  have hpc : AnalyticAt ℂ (p ∘ c) 0 := (hc.symm ▸ hp).comp hca
  let d := deriv (p ∘ c)
  have hd₀ : d 0 ≠ 0 := by
    have hd := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) hp.differentiableAt.hasFDerivAt hcu hc.symm
    change deriv (p ∘ c) 0 ≠ 0
    rwa [hd.deriv]
  have hevent : ∀ᶠ z in 𝓝 (0 : ℂ), HasDerivAt (p ∘ c) (d z) z ∧ g (D (d z)) = 0 := by
    filter_upwards [hpc.eventually_analyticAt, hconst.eventually_nhds] with z hza hz
    have hd : HasDerivAt (p ∘ c) (d z) z := hza.differentiableAt.hasDerivAt
    refine ⟨hd, e.injective ?_⟩
    have hdG : HasDerivAt (G ∘ (p ∘ c)) (G (d z)) z := G.hasFDerivAt.comp_hasDerivAt z hd
    have hzero : HasDerivAt (G ∘ (p ∘ c)) 0 z :=
      (hasDerivAt_const z (G (p x))).congr_of_eventuallyEq hz
    rw [map_zero]
    exact hdG.deriv.symm.trans hzero.deriv
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hevent
  exact ⟨r, hr, c, hc, hca.continuousAt, d, hd₀, fun z hz => hball hz⟩

end SectionConjecture.Phase2.AllHigh
