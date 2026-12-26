import SectionConjecture.LogBound.PlaneAnchor.PlaneCylinder

/-!
# Placing a cylinder in the affine or complete fibre

The map out of the affine zero locus only needs to be injective on the patch.
A branch coordinate can also be read on the corresponding boundary alone.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node

open Set
open scoped unitInterval

variable {S G : Type} {C : Chart S G} {F : Pencil S G} {y : S × G × ℂ}
  {u v L : ℂ} {f : C(I × Circle, ℂ × ℂ)}

/-- The affine zero locus in a single fibre of the pencil. -/
def Pencil.fibre (F : Pencil S G) (y : S × G × ℂ) : Set (ℂ × ℂ) :=
  {x | F.equation (y, x) = 0}

namespace Chart.Cylinder

variable (m : C.Cylinder F y u v f)

theorem mem (t : I × Circle) : m.map t ∈ C.patch F y u v := by
  rw [← m.range]
  exact mem_range_self _

/-- The lift of the chart into the affine zero locus. -/
def lift : C(I × Circle, F.fibre y) :=
  ⟨fun t => ⟨m.map t, (m.mem t).1⟩, m.map.continuous.subtype_mk _⟩

/-- The part of the affine zero locus occupied by the cylinder. -/
theorem lift_range :
    Set.range m.lift = Subtype.val ⁻¹' C.patch F y u v := by
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    exact m.mem t
  · intro h
    have hx : x.val ∈ Set.range m.map := by rw [m.range]; exact h
    obtain ⟨t, ht⟩ := hx
    exact ⟨t, Subtype.ext ht⟩

variable {T : Type} [TopologicalSpace T] (j : C(F.fibre y, T))

/-- Postcompose the same cylinder with an affine chart or its inclusion into the completion. -/
def place : C(I × Circle, T) := j.comp m.lift

theorem place_range :
    Set.range (m.place j) = j '' (Subtype.val ⁻¹' C.patch F y u v) := by
  rw [← m.lift_range, ← range_comp]
  rfl

theorem place_eq_iff (hj : InjOn j (Subtype.val ⁻¹' C.patch F y u v)) {s t : I × Circle} :
    m.place j s = m.place j t ↔ f s = f t := by
  rw [← m.eq_iff]
  exact ⟨fun h => congrArg Subtype.val (hj (m.mem s) (m.mem t) h),
    fun h => congrArg j (Subtype.ext h : m.lift s = m.lift t)⟩

/-- The coordinate readings in any target which has the original affine coordinates. -/
theorem read (x : T → ℂ × ℂ) (hx : ∀ z : F.fibre y, z.val ∈ C.patch F y u v → x (j z) = z.val)
    (t : I × Circle) : x (m.place j t) = C.xy (y, f t) :=
  (hx (m.lift t) (m.mem t)).trans (m.apply t)

theorem place_start (b : T → ℂ)
    (hb : ∀ z : F.fibre y, z.val ∈ C.patch F y u v → ‖(C.uv (y,z.val)).1‖ = ‖u‖ →
      b (j z) = (C.uv (y,z.val)).1) (z : Circle) :
    b (m.place j (0,z)) = u * z := by
  refine (hb (m.lift (0,z)) (m.mem _) ?_).trans (m.start z)
  change ‖(C.uv (y,m.map (0,z))).1‖ = ‖u‖
  simp [m.start]

theorem place_finish (b : T → ℂ)
    (hb : ∀ z : F.fibre y, z.val ∈ C.patch F y u v → ‖(C.uv (y,z.val)).2‖ = ‖v‖ →
      b (j z) = (C.uv (y,z.val)).2) (z : Circle) :
    b (m.place j (1,z)) = v * (↑(z⁻¹) : ℂ) := by
  refine (hb (m.lift (1,z)) (m.mem _) ?_).trans (m.finish z)
  change ‖(C.uv (y,m.map (1,z))).2‖ = ‖v‖
  simp [m.finish]

theorem place_injective (n : C.Cylinder F y u v (neck u v L))
    (hj : InjOn j (Subtype.val ⁻¹' C.patch F y u v)) (hu : u ≠ 0) (hl : L.re < 0) :
    Function.Injective (n.place j) :=
  fun _ _ h => neck_injective v hu hl ((n.place_eq_iff j hj).mp h)

theorem place_pinched (n : C.Cylinder F y u v (cone u v))
    (hj : InjOn j (Subtype.val ⁻¹' C.patch F y u v)) (hu : u ≠ 0) (hv : v ≠ 0)
    {s t : I × Circle} :
    n.place j s = n.place j t ↔ s = t ∨ (s.1 : ℝ) = 1 / 2 ∧ (t.1 : ℝ) = 1 / 2 :=
  (n.place_eq_iff j hj).trans (cone_eq_iff hu hv)

end Chart.Cylinder

end SectionConjecture.LogBound.PlaneAnchor.Node
