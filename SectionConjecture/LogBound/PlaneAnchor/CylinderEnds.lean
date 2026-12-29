import SectionConjecture.LogBound.PlaneAnchor.PlacedCylinder

/-!
# Detect the two exterior ends of a placed cylinder

Each coordinate reaches its full radius at precisely one end, on both
the central and smooth fibres. If the strict part of a patch misses the
exterior, this gives the two endpoint implications in `joint_inputs`.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Node

open scoped unitInterval

variable {u v L : ℂ}

/-- The second radius grows exponentially along the smooth cylinder. -/
theorem neck_norm_snd (a b L : ℂ) (t : I) (z : Circle) :
    ‖(neck a b L (t, z)).2‖ = ‖b‖ * Real.exp ((1 - (t : ℝ)) * L.re) := by
  simp [neck_rotated, traverse, Complex.norm_exp]

/-- The first radius is maximal at the initial end only. -/
theorem neck_fst_eq_iff (v : ℂ) (hu : u ≠ 0) (hl : L.re < 0) (s : I × Circle) :
    ‖(neck u v L s).1‖ = ‖u‖ ↔ s.1 = 0 := by
  obtain ⟨t, z⟩ := s
  rw [neck_norm_fst, mul_eq_left₀ (norm_ne_zero_iff.mpr hu), Real.exp_eq_one_iff,
    mul_eq_zero, or_iff_left hl.ne]
  exact Set.Icc.coe_eq_zero

/-- The second radius is maximal at the final end only. -/
theorem neck_snd_eq_iff (u : ℂ) (hv : v ≠ 0) (hl : L.re < 0) (s : I × Circle) :
    ‖(neck u v L s).2‖ = ‖v‖ ↔ s.1 = 1 := by
  obtain ⟨t, z⟩ := s
  rw [neck_norm_snd, mul_eq_left₀ (norm_ne_zero_iff.mpr hv), Real.exp_eq_one_iff,
    mul_eq_zero, or_iff_left hl.ne, sub_eq_zero, eq_comm]
  exact Set.Icc.coe_eq_one

private lemma max_zero_eq_one (x : ℝ) : max x 0 = 1 ↔ x = 1 := by
  rcases le_total 0 x with h | h
  · rw [max_eq_left h]
  · rw [max_eq_right h]
    constructor <;> intro e <;> linarith

/-- On the central cone the first coordinate attains its full radius only at the start. -/
theorem cone_fst_eq_iff (v : ℂ) (hu : u ≠ 0) (s : I × Circle) :
    ‖(cone u v s).1‖ = ‖u‖ ↔ s.1 = 0 := by
  simp only [cone, ContinuousMap.coe_mk, norm_mul, Circle.norm_coe, mul_one,
    Complex.norm_real, Real.norm_of_nonneg (le_max_right _ _)]
  rw [mul_eq_left₀ (norm_ne_zero_iff.mpr hu), max_zero_eq_one, ← Set.Icc.coe_eq_zero]
  constructor <;> intro h <;> linarith

/-- On the central cone the second coordinate attains its full radius only at the end. -/
theorem cone_snd_eq_iff (u : ℂ) (hv : v ≠ 0) (s : I × Circle) :
    ‖(cone u v s).2‖ = ‖v‖ ↔ s.1 = 1 := by
  simp only [cone, ContinuousMap.coe_mk, norm_mul, Circle.norm_coe, mul_one,
    Complex.norm_real, Real.norm_of_nonneg (le_max_right _ _)]
  rw [mul_eq_left₀ (norm_ne_zero_iff.mpr hv), max_zero_eq_one, ← Set.Icc.coe_eq_one]
  constructor <;> intro h <;> linarith

namespace Chart.Cylinder

variable {S G : Type} {C : Chart S G} {F : Pencil S G} {y : S × G × ℂ}

/-- Read the two ends of the smooth cylinder in the original chart. -/
theorem smooth_ends (m : C.Cylinder F y u v (neck u v L))
    (hu : u ≠ 0) (hv : v ≠ 0) (hl : L.re < 0) (s : I × Circle) :
    (‖(C.uv (y, m.map s)).1‖ = ‖u‖ ↔ s.1 = 0) ∧
    (‖(C.uv (y, m.map s)).2‖ = ‖v‖ ↔ s.1 = 1) := by
  rw [m.coord]
  exact ⟨neck_fst_eq_iff v hu hl s, neck_snd_eq_iff u hv hl s⟩

/-- Read the two ends of the pinched cylinder in the same chart. -/
theorem central_ends (m : C.Cylinder F y u v (cone u v))
    (hu : u ≠ 0) (hv : v ≠ 0) (s : I × Circle) :
    (‖(C.uv (y, m.map s)).1‖ = ‖u‖ ↔ s.1 = 0) ∧
    (‖(C.uv (y, m.map s)).2‖ = ‖v‖ ↔ s.1 = 1) := by
  rw [m.coord]
  exact ⟨cone_fst_eq_iff v hu s, cone_snd_eq_iff u hv s⟩

/-- Apply with `m.central_ends hu hv` for `oldEnds` and
`m.smooth_ends hu hv hl` for `nearEnds`. Only strict interior points of
the affine patch must be excluded from the exterior. -/
theorem place_ends {f : C(I × Circle, ℂ × ℂ)} (m : C.Cylinder F y u v f)
    {T O : Type} [TopologicalSpace T] [TopologicalSpace O]
    (j : C(F.fibre y, T)) (old : C(O, T))
    (ends : ∀ s, (‖(C.uv (y, m.map s)).1‖ = ‖u‖ ↔ s.1 = 0) ∧
      (‖(C.uv (y, m.map s)).2‖ = ‖v‖ ↔ s.1 = 1))
    (miss : ∀ z : F.fibre y, z.val ∈ C.patch F y u v →
      ‖(C.uv (y, z.val)).1‖ < ‖u‖ → ‖(C.uv (y, z.val)).2‖ < ‖v‖ → j z ∉ Set.range old)
    (s : I × Circle) (hs : m.place j s ∈ Set.range old) : s.1 = 0 ∨ s.1 = 1 := by
  obtain ⟨h₁, h₂⟩ := (m.mem s).2.2
  rcases h₁.lt_or_eq with h | h
  · rcases h₂.lt_or_eq with k | k
    · exact (miss (m.lift s) (m.mem s) h k hs).elim
    · exact Or.inr ((ends s).2.mp k)
  · exact Or.inl ((ends s).1.mp h)

end Chart.Cylinder
end SectionConjecture.LogBound.PlaneAnchor.Node
