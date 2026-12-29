import SectionConjecture.LogBound.PlaneAnchor.CentralCylinder
import SectionConjecture.LogBound.PlaneAnchor.ChartWindow
import SectionConjecture.LogBound.PlaneAnchor.SmoothCylinder

/-!
# The cylinder inside the original plane curve

Use the same inverse chart on the whole closed box. The central
parametrization pinches exactly the middle circle. On a nearby smooth
fibre the cylinder is embedded. In both cases the two boundary circles
are parametrized by the same branch coordinates.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node.Chart

open Set Metric
open scoped unitInterval

variable {S G : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
  [NormedAddCommGroup G] [NormedSpace ℂ G]
  {C : Chart S G} {F : Pencil S G} {y : S × G × ℂ} {r : ℝ} {u v L : ℂ}

/-- The local part of the plane curve, in the original affine coordinates. -/
def patch (C : Chart S G) (F : Pencil S G) (y : S × G × ℂ) (u v : ℂ) : Set (ℂ × ℂ) :=
  {x | F.equation (y, x) = 0 ∧ C.xy (y, C.uv (y, x)) = x ∧
    ‖(C.uv (y, x)).1‖ ≤ ‖u‖ ∧ ‖(C.uv (y, x)).2‖ ≤ ‖v‖}

/-- The parametrization includes both boundary circles and the formulas for
recovering the coordinates of any point in the patch. -/
structure Cylinder (C : Chart S G) (F : Pencil S G) (y : S × G × ℂ) (u v : ℂ)
    (f : C(I × Circle, ℂ × ℂ)) where
  map : C(I × Circle, ℂ × ℂ)
  apply : ∀ t, map t = C.xy (y, f t)
  coord : ∀ t, C.uv (y, map t) = f t
  range : Set.range map = C.patch F y u v
  start : ∀ z : Circle, (C.uv (y, map (0, z))).1 = u * z
  finish : ∀ z : Circle, (C.uv (y, map (1, z))).2 = v * (↑(z⁻¹) : ℂ)

variable (W : C.Window F y r)

include W in
private theorem cylinder_of_range (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ r)
    (f : C(I × Circle, ℂ × ℂ))
    (hf : Set.range f = {z | z.1 * z.2 = y.2.2 * C.h y ∧ ‖z.1‖ ≤ ‖u‖ ∧ ‖z.2‖ ≤ ‖v‖})
    (hs : ∀ z : Circle, (f (0,z)).1 = u * z)
    (ht : ∀ z : Circle, (f (1,z)).2 = v * (↑(z⁻¹) : ℂ)) :
    Nonempty (C.Cylinder F y u v f) := by
  have he (t) : (f t).1 * (f t).2 = y.2.2 * C.h y ∧ ‖(f t).1‖ ≤ ‖u‖ ∧ ‖(f t).2‖ ≤ ‖v‖ := by
    have h : f t ∈ range f := mem_range_self t
    rw [hf] at h
    exact h
  have hb (t) : ‖f t‖ ≤ r := by
    rw [Prod.norm_def]
    exact max_le ((he t).2.1.trans hu) ((he t).2.2.trans hv)
  let m : C(I × Circle, ℂ × ℂ) :=
    ⟨fun t => C.xy (y, f t), W.continuousOn.comp_continuous f.continuous
      (fun t => mem_closedBall_zero_iff.mpr (hb t))⟩
  have hc (t) : C.uv (y, m t) = f t := W.right _ (hb t)
  refine ⟨m, fun _ => rfl, hc, ?_, fun z => by rw [hc, hs], fun z => by rw [hc, ht]⟩
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    have h₀ : F.equation (y, m t) = 0 := (W.equation _ (hb t)).trans (sub_eq_zero.mpr (he t).1)
    exact ⟨h₀, by rw [hc]; rfl, by rw [hc]; exact (he t).2⟩
  · rintro ⟨h₀, h₁, h₂, h₃⟩
    have h := W.equation (C.uv (y, x))
      (by rw [Prod.norm_def]; exact max_le (h₂.trans hu) (h₃.trans hv))
    rw [h₁, h₀] at h
    have hmem : C.uv (y, x) ∈ range f := by
      rw [hf]
      exact ⟨sub_eq_zero.mp h.symm, h₂, h₃⟩
    obtain ⟨t, ht⟩ := hmem
    exact ⟨t, (congrArg (fun z => C.xy (y,z)) ht).trans h₁⟩

include W in
/-- On the face the patch consists of the two discs joined at the node. -/
theorem Window.central (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ r) (hy : y.2.2 = 0) :
    Nonempty (C.Cylinder F y u v (cone u v)) :=
  cylinder_of_range W hu hv _ (by rw [range_cone, hy, zero_mul]) (by simp) (by simp)

include W in
/-- Every choice of logarithm gives a parametrization of the same smooth patch. -/
theorem Window.smooth (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ r) (hu₀ : u ≠ 0) (hv₀ : v ≠ 0)
    (hl : L.re < 0) (he : u * v * Complex.exp L = y.2.2 * C.h y) :
    Nonempty (C.Cylinder F y u v (neck u v L)) :=
  cylinder_of_range W hu hv _ (by rw [neck_range hu₀ hv₀ hl.le, he])
    (neck_start u v L) (neck_finish u v L)

omit [NormedAddCommGroup S] [NormedSpace ℂ S] [NormedAddCommGroup G] [NormedSpace ℂ G]

variable {f : C(I × Circle, ℂ × ℂ)}

/-- Pulling back the coordinates detects the exact fibres of a cylinder. -/
theorem Cylinder.eq_iff (m : C.Cylinder F y u v f) {s t : I × Circle} :
    m.map s = m.map t ↔ f s = f t := by
  constructor
  · intro h
    rw [← m.coord s, ← m.coord t, h]
  · intro h
    rw [m.apply s, m.apply t, h]

theorem Cylinder.node (m : C.Cylinder F y u v (cone u v)) {s : I × Circle}
    (hs : (s.1 : ℝ) = 1 / 2) : m.map s = C.xy (y,0) := by
  rw [m.apply s, cone_half u v hs]

theorem Cylinder.pinched (m : C.Cylinder F y u v (cone u v)) (hu : u ≠ 0) (hv : v ≠ 0)
    {s t : I × Circle} :
    m.map s = m.map t ↔ s = t ∨ (s.1 : ℝ) = 1 / 2 ∧ (t.1 : ℝ) = 1 / 2 :=
  m.eq_iff.trans (cone_eq_iff hu hv)

theorem Cylinder.embedding (m : C.Cylinder F y u v (neck u v L)) (hu : u ≠ 0) (hl : L.re < 0) :
    Topology.IsClosedEmbedding m.map :=
  m.map.continuous.isClosedEmbedding fun _ _ h => neck_injective v hu hl (m.eq_iff.mp h)

end SectionConjecture.LogBound.PlaneAnchor.Node.Chart
