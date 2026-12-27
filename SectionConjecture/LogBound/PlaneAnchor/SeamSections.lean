import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.Basic

/-!
# The moving seam sections at zero time

In an axis chart of a node the curve has the equation `u * v = time * h`. Prescribing the first
axis coordinate `c` gives the point with coordinates `(c, time * h / c)`: the seam at the cut `c`.
This file proves that, for cuts in a fixed closed annulus, the seams are holomorphic families of
points on the curve, and that at time zero the seams of the charts at a perturbation `g` and at
perturbation zero agree. This is part of C2.6 of the plan on issue #2721.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node

open Filter Topology

variable {S G : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
  [NormedAddCommGroup G] [NormedSpace ℂ G]

/-- The first axis coordinate may include a fixed phase or vary in an annulus. -/
def seamPoint (xy : (S × G × ℂ) × ℂ × ℂ → ℂ × ℂ)
    (h : S × G × ℂ → ℂ) (z : (S × G × ℂ) × ℂ) : ℂ × ℂ :=
  xy (z.1, z.2, z.1.2.2 * h z.1 / z.2)

namespace SeamSections

/-- A property that holds near `(a, 0)` holds near `(a, (c, 0))` for all small `c`. -/
private theorem exists_radius {X : Type} [TopologicalSpace X] {a : X} {Q : X × ℂ × ℂ → Prop}
    (hQ : ∀ᶠ t in 𝓝 (a, (0 : ℂ × ℂ)), Q t) :
    ∃ r : ℝ, 0 < r ∧ ∀ c : ℂ, ‖c‖ ≤ r → ∀ᶠ t in 𝓝 (a, (c, (0 : ℂ))), Q t := by
  have hm : Tendsto (fun c : ℂ => (a, (c, (0 : ℂ)))) (𝓝 0) (𝓝 (a, (0 : ℂ × ℂ))) :=
    Continuous.tendsto (by fun_prop) 0
  obtain ⟨r, hr, h⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp
    (hm.eventually hQ.eventually_nhds)
  exact ⟨r, hr, fun c hc => h (mem_closedBall_zero_iff.mpr hc)⟩

/-- Near a nonzero cut in the range of the chart, the seam is analytic and lies on the curve. -/
private theorem eventually_seam {p : S} {k : G} {F : (S × G × ℂ) × ℂ × ℂ → ℂ}
    {xy : (S × G × ℂ) × ℂ × ℂ → ℂ × ℂ} {h : S × G × ℂ → ℂ}
    (hh : AnalyticAt ℂ h (p, k, 0)) {c : ℂ} (hc : c ≠ 0)
    (hQ : ∀ᶠ t in 𝓝 ((p, k, (0 : ℂ)), (c, (0 : ℂ))), AnalyticAt ℂ xy t ∧
      F (t.1, xy t) = t.2.1 * t.2.2 - t.1.2.2 * h t.1) :
    ∀ᶠ z in 𝓝 ((p, k, (0 : ℂ)), c), AnalyticAt ℂ (seamPoint xy h) z ∧
      F (z.1, seamPoint xy h z) = 0 := by
  have hv : AnalyticAt ℂ (fun z : (S × G × ℂ) × ℂ => z.1.2.2 * h z.1 / z.2)
      ((p, k, (0 : ℂ)), c) := by
    have h1 : AnalyticAt ℂ (fun z : (S × G × ℂ) × ℂ => h z.1) ((p, k, (0 : ℂ)), c) :=
      hh.fun_comp_of_eq analyticAt_fst rfl
    have h2 : AnalyticAt ℂ (fun z : (S × G × ℂ) × ℂ => z.1.2.2) ((p, k, (0 : ℂ)), c) :=
      analyticAt_snd.fun_comp_of_eq (analyticAt_snd.fun_comp_of_eq analyticAt_fst rfl) rfl
    exact (h2.mul h1).div analyticAt_snd hc
  have hm : AnalyticAt ℂ
      (fun z : (S × G × ℂ) × ℂ => (z.1, z.2, z.1.2.2 * h z.1 / z.2)) ((p, k, (0 : ℂ)), c) :=
    analyticAt_fst.prod (analyticAt_snd.prod hv)
  have ht := hm.continuousAt.tendsto
  simp only [zero_mul, zero_div] at ht
  have hne : ∀ᶠ z in 𝓝 ((p, k, (0 : ℂ)), c), z.2 ≠ 0 :=
    continuousAt_snd.eventually_ne hc
  filter_upwards [ht.eventually hQ, hv.eventually_analyticAt, hne] with z hz hvz hz0
  refine ⟨hz.1.fun_comp_of_eq
    (analyticAt_fst.prod (analyticAt_snd.prod hvz)) rfl, hz.2.trans ?_⟩
  rw [mul_div_cancel₀ _ hz0, sub_self]

end SeamSections

/-- One cut radius works at both parameter origins. On each closed subannulus,
the seam is a holomorphic family of points on the curve. The sections on the
face coincide for all allowed cuts on a single neighbourhood. -/
theorem seam_sections (p : S) (g : G)
    (F : (S × G × ℂ) × ℂ × ℂ → ℂ)
    (xy : G → (S × G × ℂ) × ℂ × ℂ → ℂ × ℂ) (h : G → S × G × ℂ → ℂ)
    (ha : ∀ k, AnalyticAt ℂ (xy k) ((p, k, 0), 0))
    (hh : ∀ k, AnalyticAt ℂ (h k) (p, k, 0))
    (he : ∀ k, ∀ᶠ t in 𝓝 ((p, k, (0 : ℂ)), (0 : ℂ × ℂ)),
      F (t.1, xy k t) = t.2.1 * t.2.2 - t.1.2.2 * h k t.1)
    (hi : ∀ᶠ t in 𝓝 ((p, g), (0 : ℂ × ℂ)),
      xy g ((t.1.1, t.1.2, 0), t.2) = xy 0 ((t.1.1, 0, 0), t.2)) :
    ∃ r : ℝ, 0 < r ∧
      (∀ k : G, k = g ∨ k = 0 → ∀ d : ℝ, 0 < d →
        ∀ᶠ y in 𝓝 (p, k, (0 : ℂ)), ∀ c : ℂ, d ≤ ‖c‖ → ‖c‖ ≤ r →
          AnalyticAt ℂ (seamPoint (xy k) (h k)) (y, c) ∧
            F (y, seamPoint (xy k) (h k) (y, c)) = 0) ∧
      ∀ᶠ s in 𝓝 (p, g), ∀ c : ℂ, ‖c‖ ≤ r →
        seamPoint (xy g) (h g) ((s.1, s.2, 0), c) =
          seamPoint (xy 0) (h 0) ((s.1, 0, 0), c) := by
  have hQ := fun k => SeamSections.exists_radius ((ha k).eventually_analyticAt.and (he k))
  obtain ⟨r₁, hr₁, h₁⟩ := hQ g
  obtain ⟨r₂, hr₂, h₂⟩ := hQ 0
  rw [nhds_prod_eq] at hi
  obtain ⟨A, hA, B, hB, hAB⟩ := eventually_prod_iff.mp hi
  have hm : Tendsto (fun c : ℂ => (c, (0 : ℂ))) (𝓝 0) (𝓝 (0 : ℂ × ℂ)) :=
    Continuous.tendsto (by fun_prop) 0
  obtain ⟨r₃, hr₃, h₃⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp (hm.eventually hB)
  refine ⟨min r₁ (min r₂ r₃), lt_min hr₁ (lt_min hr₂ hr₃), ?_, ?_⟩
  · intro k hk d hd
    have hK : IsCompact {c : ℂ | d ≤ ‖c‖ ∧ ‖c‖ ≤ min r₁ (min r₂ r₃)} := by
      refine (isCompact_closedBall (0 : ℂ) (min r₁ (min r₂ r₃))).of_isClosed_subset
        ((isClosed_le continuous_const continuous_norm).inter
          (isClosed_le continuous_norm continuous_const)) fun c hc => ?_
      exact mem_closedBall_zero_iff.mpr hc.2
    have key := hK.eventually_forall_of_forall_eventually (x₀ := (p, k, (0 : ℂ)))
      (P := fun y c => AnalyticAt ℂ (seamPoint (xy k) (h k)) (y, c) ∧
        F (y, seamPoint (xy k) (h k) (y, c)) = 0) fun c hc => by
      refine SeamSections.eventually_seam (hh k) (norm_pos_iff.mp (hd.trans_le hc.1)) ?_
      rcases hk with rfl | rfl
      · exact h₁ c (hc.2.trans (min_le_left _ _))
      · exact h₂ c (hc.2.trans ((min_le_right _ _).trans (min_le_left _ _)))
    exact key.mono fun y hy c hdc hcr => hy c ⟨hdc, hcr⟩
  · filter_upwards [hA] with s hs c hc
    have hc₃ := h₃ (mem_closedBall_zero_iff.mpr
      (hc.trans ((min_le_right _ _).trans (min_le_right _ _))))
    simpa only [seamPoint, zero_mul, zero_div] using hAB hs hc₃

end SectionConjecture.LogBound.PlaneAnchor.Node
