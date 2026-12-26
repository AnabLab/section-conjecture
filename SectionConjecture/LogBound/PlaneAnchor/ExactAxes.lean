import SectionConjecture.LogBound.PlaneAnchor.ChartDerivative
import SectionConjecture.LogBound.PlaneAnchor.SwapChart

/-!
# Exact derivatives on the two branches at a node

Let `H` be a primitive of the plane differential along regular arcs of the central
fibre (C2.7 of the plan on issue #2721). In a nodal chart each punctured axis is
such an arc, with velocity the rotated gradient times the vertical Jacobian divided
by the axis coordinate. This gives the derivative of `H` on the first axis, and on
the second one after the branches are swapped, with the opposite sign. If `H` agrees
with a regular germ on the punctured axis, the density vanishes at the node.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node

open Filter Metric Topology

namespace ExactAxes

variable {S G : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
  [NormedAddCommGroup G] [NormedSpace ℂ G]
  {F : Pencil S G} {p : S} {a : S → ℂ × ℂ} {C : Chart S G} {g : G}

/-- The inclusion of the first axis of a chart in the central fibre is analytic. -/
theorem analyticAt_axis (y : S × G × ℂ) (z : ℂ) :
    AnalyticAt ℂ (fun r : ℂ => (y, r, (0 : ℂ))) z :=
  analyticAt_const.prod (analyticAt_id.prod analyticAt_const)

/-- On the punctured first axis the primitive has logarithmic derivative the density. -/
theorem hasDerivAt_axis (hc : C.At F p a g) (hf : F.Nodal p a)
    {B : (S × G × ℂ) × ℂ × ℂ → ℂ}
    (H : ℂ × ℂ → ℂ) {O : Set (ℂ × ℂ)} (ho : O ∈ 𝓝 (a p))
    (exactOn : ∀ (γ : ℂ → ℂ × ℂ) (t l : ℂ), γ t ∈ O →
      AnalyticAt ℂ γ t → (∀ᶠ r in 𝓝 t, F.equation ((p, g, 0), γ r) = 0) →
      let P := fderiv ℂ F.equation ((p, g, 0), γ t) (0, 0, 1)
      let Q := -fderiv ℂ F.equation ((p, g, 0), γ t) (0, 1, 0)
      (P ≠ 0 ∨ Q ≠ 0) → HasDerivAt γ (P * l, Q * l) t →
      HasDerivAt (fun r => H (γ r)) (B ((p, g, 0), γ t) * l) t) :
    ∀ᶠ z in 𝓝 (0 : ℂ), z ≠ 0 →
      HasDerivAt (fun r => H (C.xy ((p, g, 0), r, 0)))
        (C.density B ((p, g, 0), z, 0) / z) z := by
  have he : C.xy ((p, g, 0), 0) = a p := hc.face.self_of_nhds.1
  have ht : Tendsto (fun r : ℂ => ((p, g, (0 : ℂ)), r, (0 : ℂ))) (𝓝 0)
      (𝓝 ((p, g, 0), 0)) := (analyticAt_axis (p, g, 0) 0).continuousAt.tendsto
  have hO : ∀ᶠ t in 𝓝 ((p, g, (0 : ℂ)), (0 : ℂ × ℂ)), C.xy t ∈ O :=
    hc.inverse.continuousAt.eventually_mem (he.symm ▸ ho)
  filter_upwards [ht.eventually (hc.crossingAt hf),
    ht.eventually hc.inverse.eventually_analyticAt, ht.eventually hO] with z hz ha hm hn
  let P := fderiv ℂ F.equation ((p, g, 0), C.xy ((p, g, 0), z, 0)) (0, 0, 1)
  let Q := -fderiv ℂ F.equation ((p, g, 0), C.xy ((p, g, 0), z, 0)) (0, 1, 0)
  let x := fun t => (C.xy t).1
  let y := fun t => (C.xy t).2
  let J := jacobian x y ((p, g, 0), z, 0)
  have hw : z * 0 = (0 : ℂ) * C.h (p, g, 0) := by rw [mul_zero, zero_mul]
  obtain ⟨-, hv⟩ := vertical_equations (x := x) (y := y) (b := fun _ => 1)
    (w := fun s => s.2.2 * C.h s) (p := P) (q := Q)
    hz.inverse.fst hz.inverse.snd (differentiableAt_const 1) hz.plane hz.equation hw rfl rfl
  obtain ⟨dx, dy⟩ := vertical_tangent (x := x) (y := y) (b := fun _ => 1)
    (w := fun s => s.2.2 * C.h s) (p := P) (q := Q)
    hz.inverse.fst hz.inverse.snd (differentiableAt_const 1) hz.plane hz.equation hw rfl rfl
    one_ne_zero
  have hd : ((0, z, -0) : (S × G × ℂ) × ℂ × ℂ) = z • (0, 1, 0) := by
    simp [Prod.smul_mk]
  simp only [hd, map_smul, smul_eq_mul, div_one] at dx dy
  have hl : HasDerivAt (fun r : ℂ => ((p, g, (0 : ℂ)), r, (0 : ℂ))) (0, 1, 0) z :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_id z).prodMk (hasDerivAt_const _ _))
  have hγ : HasDerivAt (fun r => C.xy ((p, g, 0), r, 0)) (P * (J / z), Q * (J / z)) z := by
    have h1 := hz.inverse.fst.hasFDerivAt.comp_hasDerivAt z hl
    have h2 := hz.inverse.snd.hasFDerivAt.comp_hasDerivAt z hl
    have e1 : fderiv ℂ x ((p, g, 0), z, 0) (0, 1, 0) = P * (J / z) := by
      rw [← mul_div_assoc, eq_div_iff hn, mul_comm, dx]
    have e2 : fderiv ℂ y ((p, g, 0), z, 0) (0, 1, 0) = Q * (J / z) := by
      rw [← mul_div_assoc, eq_div_iff hn, mul_comm, dy]
    exact (e1 ▸ h1).prodMk (e2 ▸ h2)
  have hPQ : P ≠ 0 ∨ Q ≠ 0 := by
    by_contra! h
    rw [h.1, h.2] at hv
    apply hn
    simpa using hv.symm
  have heq : ∀ᶠ r in 𝓝 z, F.equation ((p, g, 0), C.xy ((p, g, 0), r, 0)) = 0 := by
    filter_upwards [hl.continuousAt.eventually hz.equation] with r hr
    simpa using hr
  have key := exactOn (fun r => C.xy ((p, g, 0), r, 0)) z (J / z) hm
    (ha.comp (f := fun r : ℂ => ((p, g, (0 : ℂ)), r, (0 : ℂ))) (analyticAt_axis _ z)) heq hPQ hγ
  convert key using 1
  rw [Chart.density, Node.density, div_one, mul_div_assoc]

/-- A germ that agrees with a function on a punctured neighbourhood has the same
derivative at each nearby nonzero point. -/
theorem hasDerivAt_germ {U K f : ℂ → ℂ} (eu : ∀ᶠ z in 𝓝[≠] (0 : ℂ), U z = K z)
    (hK : ∀ᶠ z in 𝓝 (0 : ℂ), z ≠ 0 → HasDerivAt K (f z) z) :
    ∀ᶠ z in 𝓝 (0 : ℂ), z ≠ 0 → U z = K z ∧ HasDerivAt U (f z) z := by
  filter_upwards [eventually_nhdsWithin_iff.mp eu,
    (eventually_nhdsWithin_iff.mp eu).eventually_nhds, hK] with z h1 h2 h3 hz
  refine ⟨h1 hz, (h3 hz).congr_of_eventuallyEq ?_⟩
  filter_upwards [h2, isOpen_ne.mem_nhds hz] with r hr hr0 using hr hr0

/-- If a regular germ has logarithmic derivative `f`, continuous at zero, then `f 0 = 0`. -/
theorem residue_eq_zero {U f : ℂ → ℂ} (hU : AnalyticAt ℂ U 0) (hf : ContinuousAt f 0)
    (h : ∀ᶠ z in 𝓝 (0 : ℂ), z ≠ 0 → HasDerivAt U (f z / z) z) : f 0 = 0 := by
  have h0 : Tendsto (fun z => z * deriv U z) (𝓝[≠] 0) (𝓝 0) := by
    have h1 : ContinuousAt (fun z => z * deriv U z) 0 :=
      continuousAt_id.mul hU.deriv.continuousAt
    simpa using h1.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  refine tendsto_nhds_unique (hf.tendsto.mono_left nhdsWithin_le_nhds) (h0.congr' ?_)
  filter_upwards [eventually_nhdsWithin_iff.mpr h, self_mem_nhdsWithin] with z hz hn
  rw [hz.deriv, mul_div_cancel₀ _ hn]

end ExactAxes

/-- A regular primitive on each branch gives zero residue and the
two signed derivatives. No equality is imposed at the double point. -/
theorem Chart.At.exact_axes
    {S G : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {F : Pencil S G} {p : S} {a : S → ℂ × ℂ} {C : Chart S G} {g : G}
    (hc : C.At F p a g) (hf : F.Nodal p a)
    {B : (S × G × ℂ) × ℂ × ℂ → ℂ} (hb : AnalyticAt ℂ B ((p, g, 0), a p))
    (H : ℂ × ℂ → ℂ) {O : Set (ℂ × ℂ)} (ho : O ∈ 𝓝 (a p))
    (exactOn : ∀ (γ : ℂ → ℂ × ℂ) (t l : ℂ), γ t ∈ O →
      AnalyticAt ℂ γ t → (∀ᶠ r in 𝓝 t, F.equation ((p, g, 0), γ r) = 0) →
      let P := fderiv ℂ F.equation ((p, g, 0), γ t) (0, 0, 1)
      let Q := -fderiv ℂ F.equation ((p, g, 0), γ t) (0, 1, 0)
      (P ≠ 0 ∨ Q ≠ 0) → HasDerivAt γ (P * l, Q * l) t →
      HasDerivAt (fun r => H (γ r)) (B ((p, g, 0), γ t) * l) t)
    {U V : ℂ → ℂ} (hU : AnalyticAt ℂ U 0) (hV : AnalyticAt ℂ V 0)
    (eu : ∀ᶠ z in 𝓝[≠] (0 : ℂ), U z = H (C.xy ((p, g, 0), z, 0)))
    (ev : ∀ᶠ z in 𝓝[≠] (0 : ℂ), V z = H (C.xy ((p, g, 0), 0, z))) :
    C.density B ((p, g, 0), 0) = 0 ∧
    ∃ r : ℝ, 0 < r ∧ ContinuousOn U (ball 0 r) ∧ ContinuousOn V (ball 0 r) ∧
      ∀ z : ℂ, ‖z‖ < r → z ≠ 0 →
        U z = H (C.xy ((p, g, 0), z, 0)) ∧
        V z = H (C.xy ((p, g, 0), 0, z)) ∧
        HasDerivAt U (C.density B ((p, g, 0), z, 0) / z) z ∧
        HasDerivAt V (-C.density B ((p, g, 0), 0, z) / z) z := by
  have ht : Tendsto (fun r : ℂ => ((p, g, (0 : ℂ)), r, (0 : ℂ))) (𝓝 0)
      (𝓝 ((p, g, 0), 0)) := (ExactAxes.analyticAt_axis (p, g, 0) 0).continuousAt.tendsto
  have ht' : Tendsto (fun r : ℂ => ((p, g, (0 : ℂ)), (0 : ℂ), r)) (𝓝 0)
      (𝓝 ((p, g, 0), 0)) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_id)
  have hu := ExactAxes.hasDerivAt_germ eu (ExactAxes.hasDerivAt_axis hc hf H ho exactOn)
  have hv := ExactAxes.hasDerivAt_germ ev (ExactAxes.hasDerivAt_axis hc.swap hf H ho exactOn)
  refine ⟨ExactAxes.residue_eq_zero (f := fun z => C.density B ((p, g, 0), z, 0)) hU
    ((hc.analyticAt_density hb).continuousAt.tendsto.comp ht)
    (hu.mono fun z h hz => (h hz).2), ?_⟩
  obtain ⟨r, hr, hs⟩ := Metric.eventually_nhds_iff_ball.mp
    (hu.and (hv.and (hU.eventually_analyticAt.and (hV.eventually_analyticAt.and
      (ht'.eventually hc.inverse.eventually_analyticAt)))))
  refine ⟨r, hr, fun z hz => (hs z hz).2.2.1.continuousAt.continuousWithinAt,
    fun z hz => (hs z hz).2.2.2.1.continuousAt.continuousWithinAt, fun z hz hn => ?_⟩
  obtain ⟨h1, h2, -, -, hd⟩ := hs z (mem_ball_zero_iff.mpr hz)
  refine ⟨(h1 hn).1, (h2 hn).1, (h1 hn).2, ?_⟩
  have h := (h2 hn).2
  rwa [C.swap_density B (t := ((p, g, 0), z, 0)) hd.differentiableAt] at h

end SectionConjecture.LogBound.PlaneAnchor.Node
