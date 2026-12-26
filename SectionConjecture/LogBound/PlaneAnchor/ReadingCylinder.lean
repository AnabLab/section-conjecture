import SectionConjecture.LogBound.PlaneAnchor.ChartDerivative
import SectionConjecture.LogBound.PlaneAnchor.NeckFamily
import SectionConjecture.LogBound.PlaneAnchor.PlacedPaths
import SectionConjecture.LogBound.PlaneAnchor.ReadingLength

/-!
# Realizing a logarithmic reading on the plane cylinder

After fixing the chart, choose a box once for an open neighbourhood of
the node. Every smaller pair of cuts can be used for every column, for
the central cone, and for the closed neck at every logarithmic lift.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node

open Filter Topology Set
open scoped unitInterval

variable {S G : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
  [NormedAddCommGroup G] [NormedSpace ℂ G] {p : S} {a : S → ℂ × ℂ}
  {C : Chart S G} {F : Pencil S G} {g : G} {y : S × G × ℂ} {r : ℝ} {V : Set (ℂ × ℂ)}
  {J : Type} {B : J → (S × G × ℂ) × ℂ × ℂ → ℂ} {u v c : ℂ}

/-- A common closed box for the topology and differentiation of every crossing. -/
structure Chart.Box (C : Chart S G) (F : Pencil S G) (y : S × G × ℂ)
    (V : Set (ℂ × ℂ)) (r : ℝ) : Prop extends C.Window F y r where
  inside : ∀ z, ‖z‖ ≤ r → C.xy (y, z) ∈ V
  regular : ∀ z, ‖z‖ ≤ r → C.CrossingAt F y z

theorem Chart.At.box (hc : C.At F p a g) (hf : F.Nodal p a) (ho : IsOpen V) (ha : a p ∈ V) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ y in 𝓝 (p, g, (0 : ℂ)), C.Box F y V r := by
  obtain ⟨s, hs, h⟩ := hc.window ho ha
  obtain ⟨t, ht, k⟩ := hc.crossing_radius hf
  refine ⟨min s t, lt_min hs ht, ?_⟩
  filter_upwards [h, k] with y h₁ h₂
  have small {z : ℂ × ℂ} (hz : ‖z‖ ≤ min s t) := le_trans hz (min_le_left s t)
  exact ⟨⟨fun z hz => h₁.1.inverse z (small hz), fun z hz => h₁.1.right z (small hz),
      fun z hz => h₁.1.equation z (small hz)⟩, fun z hz => h₁.2 z (small hz),
    fun z hz => h₂ z (le_trans hz (min_le_right s t))⟩

theorem Chart.Box.subset (D : C.Box F y V r) (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ r) :
    C.patch F y u v ⊆ V := by
  rintro x ⟨_, e, h₁, h₂⟩
  have h := D.inside (C.uv (y, x)) (max_le (h₁.trans hu) (h₂.trans hv))
  rwa [e] at h

namespace Reading

variable (R : Reading C p g B u v c)

/-- Both cuts in a logarithmic reading are necessarily nonzero. -/
theorem cuts (R : Reading C p g B u v c) : u ≠ 0 ∧ v ≠ 0 := by
  have h : u * v ≠ 0 := by
    intro e
    exact Complex.exp_ne_zero _ (R.unit.self_of_nhds.trans (by rw [e, div_zero]))
  exact ⟨left_ne_zero_of_mul h, right_ne_zero_of_mul h⟩

/-- The cylinder, the two derivative tests and the actual crossing and waist
integrals on one sheet of a single plane fibre. -/
structure Realization (R : Reading C p g B u v c) (F : Pencil S G)
    (y : S × G × ℂ) (τ : ℂ) where
  negative : (spin * τ + R.log y).re < 0
  scale : Complex.exp (spin * τ + R.log y) = y.2.2 * (C.h y / (u * v))
  cylinder : C.Cylinder F y u v (neck u v (spin * τ + R.log y))
  crossing : ∀ t ∈ Icc (0 : ℝ) 1, let z := traverse u v (spin * τ + R.log y) t
    C.CrossingAt F y z ∧ z.1 * z.2 = y.2.2 * C.h y
  waist : ∀ t ∈ Icc (0 : ℝ) 1,
    let z := traverse u (v * Complex.exp (spin * τ + R.log y)) spin t
    C.CrossingAt F y z ∧ z.1 * z.2 = y.2.2 * C.h y
  integrals : ∀ j,
    (∫ t in (0 : ℝ)..1, (spin * τ + R.log y) *
      C.density (B j) (y, traverse u v (spin * τ + R.log y) t)) =
        R.finitePart j y + τ * R.slope j y ∧
    (∫ t in (0 : ℝ)..1, spin * C.density (B j)
      (y, traverse u (v * Complex.exp (spin * τ + R.log y)) spin t)) = R.slope j y

/-- The same neighbourhood works for the cylinders and for all columns at
all logarithmic lifts. No choice of a fundamental domain is needed. -/
theorem realize [Fintype J] (h : ∀ᶠ y in 𝓝 (p, g, (0 : ℂ)), C.Box F y V r)
    (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ r) :
    ∀ᶠ y in 𝓝 (p, g, (0 : ℂ)), C.patch F y u v ⊆ V ∧
      (y.2.2 = 0 → Nonempty (C.Cylinder F y u v (cone u v))) ∧
      ∀ τ : ℂ, Complex.exp (spin * τ) = y.2.2 → Nonempty (R.Realization F y τ) := by
  filter_upwards [h, R.length, R.crossing_bounds, R.waist_bounds,
    eventually_all.mpr (fun j => (R.crossing j).formula),
    eventually_all.mpr (fun j => (R.waist j).formula)] with y D hL hc hw h₁ h₂
  refine ⟨D.subset hu hv, D.toWindow.central hu hv, fun τ hτ => ?_⟩
  obtain ⟨hl, he, eq⟩ := hL τ hτ
  obtain ⟨m⟩ := D.toWindow.smooth hu hv R.cuts.1 R.cuts.2 hl eq
  refine ⟨hl, he, m, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨hz, hn⟩ := hc τ hτ t ht
    exact ⟨D.regular _ (hn.trans (max_le hu hv)), hz⟩
  · intro t ht
    rw [he]
    obtain ⟨hz, hn⟩ := hw t ht
    exact ⟨D.regular _ (hn.trans (max_le hu hv)), hz⟩
  · intro j
    refine ⟨(h₁ j τ hτ).2, ?_⟩
    rw [he]
    simpa only [Pi.zero_apply, mul_zero, add_zero] using (h₂ j τ hτ).2

end Reading

end SectionConjecture.LogBound.PlaneAnchor.Node
