import SectionConjecture.LogBound.PlaneAnchor.PlacedCylinder

/-!
# Common boundary labels for plane cylinders

On each boundary circle the marked coordinate is nonzero and determines the
other coordinate by the smoothing equation. These labels apply unchanged to
the pinched cone and to every choice of logarithm on a smooth fibre.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node.Chart

open scoped unitInterval

variable {S G : Type}

/-- At the lower seam the first coordinate follows the given phase. -/
def lower (A : Chart S G) (y : S × G × ℂ) (u : ℂ) (z : Circle) : ℂ × ℂ :=
  A.xy (y, u * (z : ℂ), y.2.2 * A.h y / (u * (z : ℂ)))

/-- At the upper seam the second coordinate follows the inverse phase. -/
def upper (A : Chart S G) (y : S × G × ℂ) (v : ℂ) (z : Circle) : ℂ × ℂ :=
  A.xy (y, y.2.2 * A.h y / (v * (↑(z⁻¹) : ℂ)), v * (↑(z⁻¹) : ℂ))

variable [NormedAddCommGroup S] [NormedSpace ℂ S] [NormedAddCommGroup G] [NormedSpace ℂ G]
    {A : Chart S G} {F : Pencil S G} {y : S × G × ℂ} {r : ℝ} {u v : ℂ}

/-- The coordinate product on the entire patch, including the two seams. -/
theorem Window.patch_product (W : A.Window F y r) (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ r)
    {x : ℂ × ℂ} (hx : x ∈ A.patch F y u v) :
    (A.uv (y, x)).1 * (A.uv (y, x)).2 = y.2.2 * A.h y := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := hx
  have h := W.equation (A.uv (y, x))
    (by rw [Prod.norm_def]; exact max_le (h₂.trans hu) (h₃.trans hv))
  rw [h₁, h₀] at h
  exact sub_eq_zero.mp h.symm

namespace Cylinder

variable {f : C(I × Circle, ℂ × ℂ)} (m : A.Cylinder F y u v f) (W : A.Window F y r)
    (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ r)

include W hu hv

/-- Every cylinder starts at the same lower label. -/
theorem map_lower (hu₀ : u ≠ 0) (z : Circle) : m.map (0, z) = A.lower y u z := by
  have h := W.patch_product hu hv (m.mem (0, z))
  rw [m.start z] at h
  refine (m.mem (0, z)).2.1.symm.trans ?_
  unfold lower
  apply congrArg (fun q => A.xy (y, q))
  refine Prod.ext (m.start z) ?_
  exact (eq_div_iff (mul_ne_zero hu₀ z.coe_ne_zero)).mpr ((mul_comm _ _).trans h)

/-- The inverse phase at the final end is the same on both fibres. -/
theorem map_upper (hv₀ : v ≠ 0) (z : Circle) : m.map (1, z) = A.upper y v z := by
  have h := W.patch_product hu hv (m.mem (1, z))
  rw [m.finish z] at h
  refine (m.mem (1, z)).2.1.symm.trans ?_
  unfold upper
  apply congrArg (fun q => A.xy (y, q))
  refine Prod.ext ?_ (m.finish z)
  exact (eq_div_iff (mul_ne_zero hv₀ (Circle.coe_ne_zero (z⁻¹)))).mpr h

variable {T : Type} [TopologicalSpace T]

/-- Use any representative of the lower label in the affine zero locus. -/
theorem place_lower (hu₀ : u ≠ 0) (j : C(F.fibre y, T)) (z : Circle)
    {x : F.fibre y} (hx : x.val = A.lower y u z) : m.place j (0, z) = j x :=
  congrArg j (Subtype.ext ((m.map_lower W hu hv hu₀ z).trans hx.symm) : m.lift (0, z) = x)

/-- Use any representative of the upper label in the affine zero locus. -/
theorem place_upper (hv₀ : v ≠ 0) (j : C(F.fibre y, T)) (z : Circle)
    {x : F.fibre y} (hx : x.val = A.upper y v z) : m.place j (1, z) = j x :=
  congrArg j (Subtype.ext ((m.map_upper W hu hv hv₀ z).trans hx.symm) : m.lift (1, z) = x)

end Cylinder
end SectionConjecture.LogBound.PlaneAnchor.Node.Chart
