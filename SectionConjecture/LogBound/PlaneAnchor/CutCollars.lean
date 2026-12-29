import SectionConjecture.LogBound.PlaneAnchor.CutProduct
import SectionConjecture.LogBound.PlaneAnchor.JointTurn

/-!
# Collar and turn data from one marked exterior product

Two slices use the same label at each end of each cylinder. Over a loop
the boundary sections continue to match those labels at all intermediate
times. Restricting the ambient affine inclusion to the product domain
preserves the original inclusion on every fibre.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node

open Smoothing.Necks
open scoped unitInterval

variable {S G : Type} [NormedAddCommGroup S] [NormedAddCommGroup G]
    {U K V : Set (S × G × ℂ)}

/-- Restrict the total affine family to a smaller parameter set. -/
def Pencil.restrict (F : Pencil S G) (h : V ⊆ U) : C(F.locus V, F.locus U) :=
  ⟨fun z => ⟨z.val, h z.property.1, z.property.2⟩, continuous_subtype_val.subtype_mk _⟩

/-- Restriction leaves the points above each remaining parameter unchanged. -/
@[simp] theorem Pencil.restrict_insert (F : Pencil S G) (h : V ⊆ U)
    {y : S × G × ℂ} (hy : y ∈ V) (x : F.fibre y) :
    F.restrict h (Pencil.insert (F := F) hy x) = Pencil.insert (F := F) (h hy) x :=
  rfl

namespace Chart.Cuts.Product

variable [NormedSpace ℂ S] [NormedSpace ℂ G]
    {X O Y : Type} [TopologicalSpace X] [TopologicalSpace O] [TopologicalSpace Y]
    {F : Pencil S G} {r : ℝ} {π : X → S × G × ℂ}
    {j : C(F.locus U, X)} {i : C(Y, X)}

/-- The pinched and smooth fibres have the same marked exterior and exactly
the prescribed intersections with the assembled cylinders. -/
theorem Slice.collars {E Z : Type} [TopologicalSpace E] [DiscreteTopology E] [TopologicalSpace Z]
    {A : E → Chart S G} {u v L : E → ℂ} {H : Cuts F A U K r u v}
    {P : H.Product π j V O} {a b : ↥V} {i₀ : C(Z, X)}
    (D₀ : P.Slice a i₀) (D : P.Slice b i)
    (c : ∀ e, (A e).Cylinder F a.val (u e) (v e) (cone (u e) (v e)))
    (m : ∀ e, (A e).Cylinder F b.val (u e) (v e) (neck (u e) (v e) (L e)))
    (hl : ∀ e, (L e).re < 0) :
    CollarInputs D₀.old D.old (assemble fun e => (c e).place D₀.affine)
      (assemble fun e => (m e).place D.affine) (placedNodes c D₀.affine) waistTime :=
  placed_inputs c m H.left H.right hl D₀.affine D.affine D₀.aff_inj D.aff_inj
    (H.windows.cut_apart H.below H.above (H.sub (P.sub a.property)))
    (H.windows.cut_apart H.below H.above (H.sub (P.sub b.property)))
    D₀.old D.old D₀.old_inj D.old_inj D₀.range D.range
    (fun e => P.label (e, false)) (fun e => P.label (e, true))
    (fun e z => ⟨(D.ends (m e) z).1, (D₀.ends (c e) z).1⟩)
    (fun e z => ⟨(D.ends (m e) z).2, (D₀.ends (c e) z).2⟩)

/-- The turn starts with the exact exterior and neck inclusions of the
chosen slice. Each moving neck follows the two labels of that product. -/
theorem Slice.turn {E : Type} [TopologicalSpace (Option E)] [DiscreteTopology (Option E)]
    {A : Option E → Chart S G} {u v : Option E → ℂ} {H : Cuts F A U K r u v}
    {P : H.Product π j V O} (a : C(I, ↥V)) (ha : a 1 = a 0)
    (D : P.Slice (a 0) i) (base : ∀ z, π (j z) = z.val.1)
    (L : Option E → C(I, ℂ)) (hl : ∀ e t, (L e t).re < 0)
    (gain : ∀ e, L e 1 = L e 0 + spin)
    (m : ∀ e t, (A e).Cylinder F (a t).val (u e) (v e) (neck (u e) (v e) (L e t))) :
    Nonempty (Turn π (fun t => (a t).val) i D.old
      (assemble fun e => (m e 0).place D.affine)) := by
  let inc := F.restrict (P.sub.trans H.sub)
  refine placed_turn (π := π) (β := fun t => (a t).val) (f := i) (near := D.old)
    a ha A r u v L (fun e t => H.windows.window e _ (H.sub (P.sub (a t).property)))
    (fun e => (H.below e).le) (fun e => (H.above e).le) hl gain m
    (j.comp inc) (fun t x => base (inc (Pencil.insert (F := F) (a t).property x))) D.affine
    (fun x => (D.inc x).symm) P.map (fun t => P.base (a t)) (fun o => (D.eq o).symm) D.embed
    (fun e => P.label (e, false)) (fun e => P.label (e, true)) ?_ ?_
  · intro e z t
    exact (P.rim (a t) (e, false) z).trans (H.rim_lift j (P.sub (a t).property) (m e t) z).1
  · intro e z t
    exact (P.rim (a t) (e, true) z).trans (H.rim_lift j (P.sub (a t).property) (m e t) z).2

end Chart.Cuts.Product
end SectionConjecture.LogBound.PlaneAnchor.Node
