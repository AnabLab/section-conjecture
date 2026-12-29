import SectionConjecture.LogBound.PlaneAnchor.ModelRange
import SectionConjecture.LogBound.PlaneAnchor.ProbeMaps

/-!
# The four sides of the moving cylinder in the closed box

Use the same model for the whole segment. The two end surfaces and
both marked tracks land in its image, including the node at time zero.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node.Chart.Cuts

open Set
open scoped unitInterval

variable {S G E X O Y : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [TopologicalSpace X] [TopologicalSpace O]
    [TopologicalSpace Y] {F : Pencil S G} {A : E → Chart S G}
    {U K V : Set (S × G × ℂ)} {r : ℝ} {u v : E → ℂ} {π : X → S × G × ℂ}
    {j : C(F.locus U, X)} {H : Cuts F A U K r u v} {P : H.Product π j V O}
    {i : C(Y, X)} {p : S} {g : G} {w : ℂ} {h : C(I, ℂ)} {e : E}
    (inside : ∀ t, rayParameter p g w t ∈ V)
    (hh : ∀ t, h t = (A e).h (rayParameter p g w t))
    (base : ∀ a, π (j a) = a.val.1)

/-- The path in the domain of the common exterior product. -/
def ray : C(I, ↥V) :=
  ⟨fun t => ⟨_, inside t⟩, (rayParameter p g w).continuous.subtype_mk _⟩

/-- Every placed cylinder, including the central cone, lies in the box
at its own point of the segment. -/
theorem Product.Slice.in_model {t : I} (D : P.Slice (ray inside t) i)
    {f : C(I × Circle, ℂ × ℂ)}
    (m : (A e).Cylinder F (ray inside t).val (u e) (v e) f) (q : I × Circle) :
    D.into base (ray inside) (m.place D.affine q) ∈
      Set.range (H.modelMap e (fun t => P.sub (inside t)) hh base) := by
  apply (H.mem_range_modelMap _ _ _ _ _).mpr
  exact ⟨Pencil.insert (F := F) (H.sub (P.sub (inside t))) (m.lift q),
    (D.inc _).symm, m.mem q⟩

/-- The marked rim in the total pullback stays in the corresponding closed box. -/
theorem Product.rim_in_model (P : H.Product π j V O) (rev : C(I, I))
    (d : Bool) (z : Circle) (t : I) :
    P.sweep (ray inside) rev (t, P.label (e, d) z) ∈
      Set.range (H.modelMap e (fun t => P.sub (inside t)) hh base) := by
  apply (H.mem_range_modelMap _ _ _ _ _).mpr
  rw [P.sweep_rim]
  let y := rayParameter p g w (rev t)
  have hy : y ∈ K := P.sub (inside _)
  refine ⟨H.point e d hy z, (H.rim_eq j (e, d) hy z).symm, ?_⟩
  have W := H.windows.window e y (H.sub hy)
  have a := (H.below e).le
  have b := (H.above e).le
  have c := (H.small e y hy).le
  cases d
  · exact (W.lower_label (H.left e) a b c z).1
  · exact (W.upper_label (H.right e) a b c z).1

/-- Membership of the smooth rim in the exterior fixes the entire seam
track, by injectivity on that exterior. -/
theorem Product.Slice.seam_in_model (D : P.Slice (ray inside 1) i)
    {f : C(I × Circle, ℂ × ℂ)}
    (m : (A e).Cylinder F (ray inside 1).val (u e) (v e) f) (rev : C(I, I))
    (s : I) (z : Circle) (o : O) (hs : s = 0 ∨ s = 1)
    (ho : D.old o = m.place D.affine (s, z)) (t : I) :
    P.sweep (ray inside) rev (t, o) ∈
      Set.range (H.modelMap e (fun t => P.sub (inside t)) hh base) := by
  rcases hs with rfl | rfl
  · rw [D.old_inj (ho.trans (D.ends m z).1.symm)]
    exact P.rim_in_model inside hh base rev false z t
  · rw [D.old_inj (ho.trans (D.ends m z).2.symm)]
    exact P.rim_in_model inside hh base rev true z t

end SectionConjecture.LogBound.PlaneAnchor.Node.Chart.Cuts
