import SectionConjecture.AbelianVarieties.Subvariety.Component

/-!
# Differences in the second factor

If a torsion coset contains the slice of Proposition 7.4, its underlying
subgroup contains the whole second factor. The identity component of
the vertical intersection contains the translate U − u, because the
translate is connected and contains zero.
-/

open CategoryTheory AlgebraicGeometry SAV TopologicalSpace

namespace SectionConjecture.AV

noncomputable section

variable {k : Type} [Field k] {G B : AbVar k} [IsAlgClosed k]

omit [IsAlgClosed k] in
theorem prodPoint_sub (x x' : G.Point k) (y y' : B.Point k) :
    prodPoint (x - x') (y - y') = prodPoint x y - prodPoint x' y' :=
  map_sub (prodEquiv G B k).symm (x, y) (x', y')

namespace Subvariety

variable (D : Subvariety (G.prod B))

/-- The vertical intersection with D. -/
def vertical : Set B.sch.left := (slice (0 : G.Point k) B).left ⁻¹' D.carrier

omit [IsAlgClosed k] in
theorem mem_vertical (u : B.Point k) : image u ∈ D.vertical ↔
    prodPoint (0 : G.Point k) u ∈ D.points := by
  change (slice (0 : G.Point k) B).left (image u) ∈ D.carrier ↔ _
  rw [slice_image_self, D.mem_points]
  rfl

omit [IsAlgClosed k] in
theorem vertical_closed : IsClosed D.vertical :=
  D.closed.preimage (slice _ _).left.continuous

omit [IsAlgClosed k] in
theorem vertical_zero : image (0 : B.Point k) ∈ D.vertical := by
  rw [D.mem_vertical, prodPoint_zero]
  exact D.points.zero_mem

omit [IsAlgClosed k] in
theorem vertical_sub (x y : B.Point k) (hx : image x ∈ D.vertical) (hy : image y ∈ D.vertical) :
    image (x - y) ∈ D.vertical := by
  have h := D.points.sub_mem ((D.mem_vertical _).mp hx) ((D.mem_vertical _).mp hy)
  rwa [← prodPoint_sub, sub_self, ← D.mem_vertical] at h

theorem vertical_all {U : Set B.sch.left} (hU : IsClosed U) (hirr : IsIrreducible U)
    (hgen : ∀ (C : Subvariety B) (u : B.Point k),
      (∀ x : B.Point k, image x ∈ U → x - u ∈ C.points) → B.dim ≤ C.dim)
    {u : B.Point k} (hu : image u ∈ U)
    (hdiff : ∀ x : B.Point k, image x ∈ U → prodPoint (0 : G.Point k) (x - u) ∈ D.points) :
    ∀ x : B.Point k, prodPoint (0 : G.Point k) x ∈ D.points := by
  let C := identityComponent D.vertical D.vertical_closed D.vertical_zero D.vertical_sub
  have hsub : (shift u).left '' U ⊆ D.vertical := by
    apply Set.mapsTo_iff_image_subset.mp
    apply closed_subset_of_points (G := B) hU (D.vertical_closed.preimage (shift u).left.continuous)
    intro x hx
    change (shift u).left (image x) ∈ D.vertical
    rw [shift_image, D.mem_vertical]
    exact hdiff x hx
  have h₀ : image (0 : B.Point k) ∈ (shift u).left '' U :=
    ⟨_, hu, by rw [shift_image, sub_self]⟩
  have hC : (shift u).left '' U ⊆ C.carrier :=
    (hirr.isConnected.isPreconnected.image _ (shift u).left.continuous.continuousOn
      ).subset_connectedComponentIn h₀ hsub
  have hd := hgen C u (fun x hx => hC ⟨_, hx, shift_image _ _⟩)
  have he : C.carrier = Set.univ := C.eq_univ_of_dim hd
  intro x
  exact (D.mem_vertical x).mp ((connectedComponentIn_subset D.vertical (image (0 : B.Point k)))
    (show image x ∈ C.carrier from he.symm ▸ Set.mem_univ _))

end Subvariety

end
end SectionConjecture.AV
