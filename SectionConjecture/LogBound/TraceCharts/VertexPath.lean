import SectionConjecture.LogBound.TraceCharts.MarkCorner
import SectionConjecture.LogBound.TraceCharts.PathCoordinates
import SectionConjecture.LogBound.MovingGates.Lit
import SectionConjecture.LogBound.Specialize.Run

/-!
# Following a vertex marking along a displacement of the base

Trmean 243–250. Keep the sampled root away from zero and vary the
ordinary coordinates. First compare the two readings of the chart
in étale coordinates. Then their points on the punctured line
agree, so the initial equality persists throughout the level.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open VolumeComparison Puiseux Arith MarkedCharts MovingGates Polynomial Filter Topology
open scoped Classical

variable {S : Bottom} {M : MarkedChart S} {U : Coords S} {c : S.A}
  {γ : M.F.A →+* Puiseux U.Var qbar} (τ : qbar →+* ℂ)
  {Y : Type} [TopologicalSpace Y] {D : Set Y}
  {w : Y → U.Var → ℂ} {v : Y → M.F.A →+* ℂ}

private theorem larger_corner {J : Type} {e : J → ℕ+} {r : J → ℝ} {z : J → ℂ}
    (h : ∀ j, ‖z j‖ < rad e r j) :
    ∃ t : J → ℝ, (∀ j, r j < t j) ∧ ∀ j, ‖z j‖ < rad e t j := by
  have hx (j) : ∃ s : ℝ, r j < s ∧ ‖z j‖ < Real.exp (-(s / ((e j).val : ℝ))) := by
    have ha : ∀ᶠ s in 𝓝[>] r j, ‖z j‖ < Real.exp (-(s / ((e j).val : ℝ))) :=
      (show Continuous (fun s : ℝ => Real.exp (-(s / ((e j).val : ℝ)))) by fun_prop).continuousAt
        |>.eventually (lt_mem_nhds (h j)) |>.filter_mono nhdsWithin_le_nhds
    exact (eventually_mem_nhdsWithin.and ha).exists
  choose t ht ht' using hx
  exact ⟨t, ht, ht'⟩

private theorem eval_vertex_line {w : U.Var → ℂ}
    (hγ : IsVertex M U c (if c ∈ S.C.holes then X else 0) γ)
    (ha : ∀ f, Absolute τ w (γ f)) :
    eval τ w (γ (algebraMap S.C.B M.F.A S.C.w)) =
      eval τ w (γ (Jet.origin S.C M.F c)) +
        if c ∈ S.C.holes then (w none) ^ M.e.val else 0 := by
  have hb : Absolute τ w (U.baseSeries M.q c) := by rw [← hγ.base]; exact ha _
  have he : γ (Jet.origin S.C M.F c) = U.baseSeries M.q c := hγ.base c
  rw [he, hγ.line, vertexLine]
  by_cases hc : c ∈ S.C.holes
  · have hz : Absolute τ w U.zRoot := by
      apply absolute_single
      intro j _
      cases j <;> simp
    obtain ⟨hp, he', -⟩ := Specialize.absolute_eval_pow hz M.e.val
    rw [ite_eq_left hc, eval₂_X, ite_eq_left hc, eval_add hb hp, he', ← U.sew_X_none,
      EndpointBase.eval_sew_X_none]
  simp [hc]

/-- An initial identity with the formal marking persists on any
connected path of graph readings. The coordinate and line identities
hold pointwise and do not require a common radius for the rooms. -/
theorem eval_along_vertex (hD : IsPreconnected D)
    (hγ : IsVertex M U c (if c ∈ S.C.holes then X else 0) γ)
    {ink : Ink U.Var} (hp : Runs ink (rootOrders M U) none γ)
    (hw : ContinuousOn w D)
    (hr : ∀ y ∈ D, ∀ j, ‖w y j‖ < rad (rootOrders M U) (ink.h (Emb.ofCompleted none τ)) j)
    (hn : ∀ y ∈ D, w y none ≠ 0)
    (hv : ∀ f, ContinuousOn (fun y => v y f) D)
    (hs : ∀ y ∈ D, ∀ i, v y (Jet.origin S.C M.F (U.u i)) =
      τ (M.q (U.u i)) + w y (some i))
    (hl : ∀ y ∈ D, v y (Jet.coord S.C M.F) = v y (Jet.origin S.C M.F c) +
      if c ∈ S.C.holes then w y none ^ M.e.val else 0)
    {y₀ : Y} (hy₀ : y₀ ∈ D) (h₀ : ∀ f, v y₀ f = eval τ (w y₀) (γ f)) :
    ∀ y ∈ D, ∀ f, v y f = eval τ (w y) (γ f) := by
  have ha (y) (hy : y ∈ D) : ∀ f, Absolute τ (w y) (γ f) ∧
      ContinuousAt (fun z => eval τ z (γ f)) (w y) := by
    obtain ⟨t, ht, ht'⟩ := larger_corner (hr y hy)
    obtain ⟨p, hl, he⟩ := hp.sample_corner τ ht ht' (hn y hy)
    exact fun f => ⟨(he f).1, ((he f).2.holomorphic hl (he f).1.regular).continuousAt⟩
  let p : Y → M.F.A →+* ℂ := fun y =>
    if hy : y ∈ D then
      (evalRingHom τ (w y)).comp (γ.codRestrict (absoluteRing τ (w y)) (fun f => (ha y hy f).1))
    else v y
  have he (y) (hy : y ∈ D) (f) : p y f = eval τ (w y) (γ f) := by
    simp only [p, hy, ↓reduceDIte]
    rfl
  have hc (f) : ContinuousOn (fun y => p y f) D := by
    intro y hy
    exact ((ha y hy f).2.comp_continuousWithinAt (hw y hy)).congr
      (fun z hz => he z hz f) (he y hy f)
  have he₀ : v y₀ = p y₀ := RingHom.ext fun f => (h₀ f).trans (he y₀ hy₀ f).symm
  let π := Jet.origin S.C M.F
  have hb : Set.EqOn (fun y => (v y).comp π) (fun y => (p y).comp π) D := by
    refine EtaleLift.eqOn_of_coords U hD (fun x => hv (π x)) (fun x => hc (π x))
      (fun y hy i => ?_) hy₀ (by rw [he₀])
    change v y (Jet.origin S.C M.F (U.u i)) = p y (algebraMap S.C.B M.F.A
      (algebraMap S.A S.C.B (U.u i)))
    rw [hs y hy, he _ hy, hγ.base]
    exact (TaylorPoint.eval_chartSeries_u U M.q τ (w y) i).symm
  have hline (y) (hy : y ∈ D) :
      (v y).comp (algebraMap S.C.B M.F.A) = (p y).comp (algebraMap S.C.B M.F.A) := by
    apply S.C.hom_ext
    · exact fun x => RingHom.congr_fun (hb hy) x
    · change v y (Jet.coord S.C M.F) = p y (algebraMap S.C.B M.F.A S.C.w)
      rw [hl y hy, he _ hy, eval_vertex_line τ hγ (fun f => (ha y hy f).1)]
      exact congrArg (· + _) ((RingHom.congr_fun (hb hy) c).trans (he y hy _))
  have hall := EtaleLift.eqOn_of_isPreconnected (P := S.C.B) hD hv hc
    (fun y hy x => RingHom.congr_fun (hline y hy) x) hy₀ he₀
  exact fun y hy f => (RingHom.congr_fun (hall hy) f).trans (he y hy f)

end

end SectionConjecture.LogBound.TraceCharts
