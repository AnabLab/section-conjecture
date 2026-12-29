import SectionConjecture.LogBound.PlaneAnchor.ChartDensity
import SectionConjecture.LogBound.PlaneAnchor.FaceGerms

/-!
# Periods of the same node over different perturbations

For each perturbation use one bidisc and one logarithm for every numerator.
The readings at zero time agree with those for the pencil with no higher
perturbation, as germs in the other parameters. The positive waist in this
chart gives the coefficient of logarithmic time in the crossing.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node

open Filter Topology

variable {S G : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
  [NormedAddCommGroup G] [NormedSpace ℂ G]
  {F : Pencil S G} {p : S} {a : S → ℂ × ℂ}
  {J : Type} {B : J → (S × G × ℂ) × ℂ × ℂ → ℂ}

/-- A logarithmic crossing and its positive waist in the original parameters. -/
structure Reading (C : Chart S G) (p : S) (g : G)
    (B : J → (S × G × ℂ) × ℂ × ℂ → ℂ) (u v c : ℂ) where
  log : S × G × ℂ → ℂ
  finitePart : J → S × G × ℂ → ℂ
  slope : J → S × G × ℂ → ℂ
  regular : AnalyticAt ℂ log (p, g, 0)
  initial : log (p, g, 0) = c
  unit : ∀ᶠ y in 𝓝 (p, g, (0 : ℂ)), Complex.exp (log y) = C.h y / (u * v)
  crossing : ∀ j, Expansion (p, g, 0) (fun y => y.2.2)
    (fun y τ t => (spin * τ + log y) *
      C.density (B j) (y, traverse u v (spin * τ + log y) t)) (finitePart j) (slope j)
  waist : ∀ j, Expansion (p, g, 0) (fun y => y.2.2)
    (fun y _ t => spin *
      C.density (B j) (y, traverse u (v * (y.2.2 * (C.h y / (u * v)))) spin t)) (slope j) 0

namespace Charts

variable (A : Charts F p a) (g : G) {u v c : ℂ}

private theorem same_log
    (R : Reading (A.chart g) p g B u v c) (R₀ : Reading (A.chart 0) p 0 B u v c) :
    ∀ᶠ t in 𝓝 (p, g), R.log (t.1, t.2, 0) = R₀.log (t.1, 0, 0) := by
  have ht : Tendsto (fun t : S × G => (t.1, t.2, (0 : ℂ))) (𝓝 (p,g)) (𝓝 (p,g,0)) :=
    continuousAt_fst.tendsto.prodMk_nhds (continuousAt_snd.tendsto.prodMk_nhds tendsto_const_nhds)
  have ht₀ : Tendsto (fun t : S × G => (t.1, (0 : G), (0 : ℂ))) (𝓝 (p,g)) (𝓝 (p,0,0)) :=
    continuousAt_fst.tendsto.prodMk_nhds tendsto_const_nhds
  have ht' := (continuous_fst.prodMk (continuous_const (y := (0 : G)))).tendsto (p,g)
  refine log_germ (R.regular.continuousAt.tendsto.comp ht)
    (R₀.regular.continuousAt.tendsto.comp ht₀) (R.initial.trans R₀.initial.symm) ?_
  filter_upwards [ht.eventually R.unit, ht₀.eventually R₀.unit, (A.valid g).face,
    ht'.eventually (A.valid 0).face] with t h h' he he'
  exact h.trans ((congrArg (· / (u * v)) (he.2.trans he'.2.symm)).trans h'.symm)

variable [FiniteDimensional ℂ S] [FiniteDimensional ℂ G] [Fintype J]

/-- At any two corresponding points on the central face the logarithms, finite
parts and slopes of all the readings agree, with a common choice of cuts. -/
theorem periods
    (hb : ∀ g j, AnalyticAt ℂ (B j) ((p, g, 0), a p))
    (he : ∀ j, ∀ᶠ t in 𝓝 ((p, g), a p),
      B j ((t.1.1, t.1.2, 0), t.2) = B j ((t.1.1, 0, 0), t.2)) :
    ∃ r : ℝ, 0 < r ∧ ∀ u v : ℂ, ‖u‖ < r → ‖v‖ < r →
      ∀ c : ℂ, Complex.exp c = -F.first (p, a p) / (u * v) →
      ∃ (R : Reading (A.chart g) p g B u v c) (R₀ : Reading (A.chart 0) p 0 B u v c),
        ∀ᶠ t in 𝓝 (p, g), R.log (t.1, t.2, 0) = R₀.log (t.1, 0, 0) ∧
          ∀ j, R.finitePart j (t.1, t.2, 0) = R₀.finitePart j (t.1, 0, 0) ∧
            R.slope j (t.1, t.2, 0) = R₀.slope j (t.1, 0, 0) := by
  let e := parameterEquiv (S × G × ℂ)
  have aux (k : G) := centred_expansions e
    (fun j => (A.valid k).analyticAt_density (hb k j))
    (w := fun y => y.2.2) (analyticAt_snd.comp analyticAt_snd) rfl (A.valid k).unit
  obtain ⟨D, r, hr, hD, h⟩ := aux g
  obtain ⟨D₀, r₀, hr₀, hD₀, h₀⟩ := aux 0
  refine ⟨min r r₀, lt_min hr hr₀, ?_⟩
  intro u v hu hv c hc
  obtain ⟨hu, hu₀⟩ := lt_min_iff.mp hu
  obtain ⟨hv, hv₀⟩ := lt_min_iff.mp hv
  obtain ⟨l, hl, hlc, hl', hE⟩ := h u v hu hv c (by rw [(A.valid g).face.self_of_nhds.2]; exact hc)
  obtain ⟨l₀, hl₀, hlc₀, hl₀', hE₀⟩ := h₀ u v hu₀ hv₀ c (by
    rw [(A.valid 0).face.self_of_nhds.2]; exact hc)
  let R : Reading (A.chart g) p g B u v c :=
    ⟨l, _, _, hl, hlc, hl', fun j => (hE j).1, fun j => (hE j).2⟩
  let R₀ : Reading (A.chart 0) p 0 B u v c :=
    ⟨l₀, _, _, hl₀, hlc₀, hl₀', fun j => (hE₀ j).1, fun j => (hE₀ j).2⟩
  refine ⟨R, R₀, (A.same_log g R R₀).and (eventually_all.mpr fun j => ?_)⟩
  have ht : Tendsto (fun t : S × G => (t.1, t.2, (0 : ℂ))) (𝓝 (p,g)) (𝓝 (p,g,0)) :=
    continuousAt_fst.tendsto.prodMk_nhds (continuousAt_snd.tendsto.prodMk_nhds tendsto_const_nhds)
  have ht₀ : Tendsto (fun t : S × G => (t.1, (0 : G), (0 : ℂ))) (𝓝 (p,g)) (𝓝 (p,0,0)) :=
    continuousAt_fst.tendsto.prodMk_nhds tendsto_const_nhds
  have H := (D j).pulled_face (D₀ j) (lt_min (hu.trans (hD j)) (hu₀.trans (hD₀ j)))
    (lt_min (hv.trans (hD j)) (hv₀.trans (hD₀ j))) ht ht₀ (A.density_face g (he j))
  filter_upwards [H, A.same_log g R R₀] with t ht' hl'
  change l (t.1, t.2, 0) = l₀ (t.1, 0, 0) at hl'
  simpa only [R, R₀, zero_mul, mul_zero, hl'] using ht' (l (t.1, t.2, 0))

end Charts

end SectionConjecture.LogBound.PlaneAnchor.Node
