import SectionConjecture.LogBound.PlaneAnchor.CylinderSweep
import SectionConjecture.LogBound.PlaneAnchor.ExteriorTurn
import SectionConjecture.LogBound.PlaneAnchor.JointCylinders

/-!
# Combining the exterior product with the plane charts

The path of parameters is common to all the nodes. Each smoothing unit
has its own logarithm. The reference necks are placed by a single affine
inclusion in the fibre, the moving charts by a single inclusion of the
affine family in the total space.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing.Necks

open Node
open scoped unitInterval

variable {S G : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {F : Pencil S G} {U : Set (S × G × ℂ)}
    {X Y E B O : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace O]
    [TopologicalSpace (Option E)] [DiscreteTopology (Option E)]
    {π : X → B} {β : I → B} {f : Y → X} {near : C(O, Y)}

/-- Placing the lifted turn over a common path gives the turn data
for the signed sweep of the based loops. Only the two boundary circles
of each moving plane chart have to be checked against the exterior. -/
theorem placed_turn (a : C(I, ↥U)) (ha : a 1 = a 0)
    (A : Option E → Chart S G) (r : ℝ) (u v : Option E → ℂ) (L : Option E → C(I, ℂ))
    (W : ∀ e t, (A e).Window F (a t).val r)
    (hu : ∀ e, ‖u e‖ ≤ r) (hv : ∀ e, ‖v e‖ ≤ r)
    (h : ∀ e t, (L e t).re < 0) (turn : ∀ e, L e 1 = L e 0 + spin)
    (m : ∀ e t, (A e).Cylinder F (a t).val (u e) (v e) (neck (u e) (v e) (L e t)))
    (j : C(F.locus U, X)) (proj : ∀ t x, π (j (Pencil.insert (a t).property x)) = β t)
    (k : C(F.fibre (a 0).val, Y))
    (inc : ∀ x, j (Pencil.insert (a 0).property x) = f (k x))
    (M : C(↥U × O, X)) (base : ∀ t o, π (M (a t, o)) = β t)
    (start : ∀ o, M (a 0, o) = f (near o)) (hf : Function.Injective f)
    (lower upper : Option E → Circle → O)
    (lo : ∀ e z t, M (a t, lower e z) =
      j (Pencil.insert (a t).property ((m e t).lift (0, z))))
    (up : ∀ e z t, M (a t, upper e z) =
      j (Pencil.insert (a t).property ((m e t).lift (1, z)))) :
    Nonempty (Turn π β f near (assemble (fun e => (m e 0).place k))) := by
  let y := fun t => (a t).val
  have cy : Continuous y := continuous_subtype_val.comp a.continuous
  have ey : y 1 = y 0 := congrArg Subtype.val ha
  let N := assemble fun e => (m e 0).place k
  have moving (e : Option E) := Chart.Cylinder.moving (N := N) (m e)
    (fun t => (a t).property) cy (L e).continuous (W e) (hu e) (hv e) (h e) ey (turn e)
    j proj k inc e (fun _ => rfl)
  choose D hd using moving
  exact ⟨Turn.of_product M a ha base start hf D lower upper
    (fun e z t => (lo e z t).trans (hd e (t, 0, z)).symm)
    (fun e z t => (up e z t).trans (hd e (t, 1, z)).symm)⟩

end SectionConjecture.LogBound.PlaneAnchor.Smoothing.Necks
