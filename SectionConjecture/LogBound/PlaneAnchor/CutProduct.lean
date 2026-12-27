import SectionConjecture.LogBound.PlaneAnchor.CutRims
import SectionConjecture.LogBound.PlaneAnchor.CutFibre
import SectionConjecture.LogBound.PlaneAnchor.SliceProduct

/-!
# The same marked exterior in all completed plane fibres

The parameter set of the product can be smaller than the domain of the affine
chart. Lift both inclusions to an arbitrary realization of a Cartesian fibre,
keeping the equations in the common total space.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node.Chart.Cuts

open Smoothing.Exterior Set Topology
open scoped unitInterval

variable {S G E X O Y : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [TopologicalSpace X]
    [TopologicalSpace O] [TopologicalSpace Y]
    {F : Pencil S G} {A : E → Chart S G} {U K V : Set (S × G × ℂ)} {r : ℝ}
    {u v : E → ℂ} {π : X → S × G × ℂ} {j : C(F.locus U, X)} {H : Cuts F A U K r u v}

/-- The closed exterior in the complete family. -/
def exterior (_ : Cuts F A U K r u v) (π : X → S × G × ℂ) (j : C(F.locus U, X)) : Set X :=
  (π ⁻¹' K) \ ⋃ e, {x | x ∈ (A e).region j r ∧ ‖(A e).coordinates j (u e) (v e) x‖ < 1}

/-- A common exterior parametrized over a smaller base, fixing both ends
of every marked cylinder with their prescribed angular coordinates. -/
structure Product (H : Cuts F A U K r u v) (π : X → S × G × ℂ) (j : C(F.locus U, X))
    (V : Set (S × G × ℂ)) (O : Type) [TopologicalSpace O] where
  sub : V ⊆ K
  map : C(↥V × O, X)
  base : ∀ s o, π (map (s, o)) = s.val
  inj : ∀ s, Function.Injective (fun o => map (s, o))
  hits : ∀ s x, (∃ o, map (s, o) = x) ↔ x ∈ H.exterior π j ∧ π x = s.val
  label : E × Bool → Circle → O
  rim : ∀ s i z, map (s, label i z) = H.rim j i s.val z

namespace Product

variable (P : H.Product π j V O) {s : ↥V} {i : C(Y, X)}

/-- Two injective maps into the Cartesian fibre, with the exact strict
deletion and the two comparison equations back in the total space. -/
structure Slice (P : H.Product π j V O) (s : ↥V) (i : C(Y, X)) where
  embed : Function.Injective i
  affine : C(F.fibre s.val, Y)
  old : C(O, Y)
  inc : ∀ a, i (affine a) = j (Pencil.insert (H.sub (P.sub s.property)) a)
  eq : ∀ o, i (old o) = P.map (s, o)
  aff_inj : Function.Injective affine
  old_inj : Function.Injective old
  range : Set.range old = (⋃ e, affine '' (A e).strictPatch F s.val (u e) (v e))ᶜ

/-- Passage from the total family to the completed fibre. -/
theorem slice (hj : Function.Injective j) (base : ∀ t, π (j t) = t.val.1)
    (s : ↥V) (i : C(Y, X)) (hi : IsEmbedding i) (hr : Set.range i = {x | π x = s.val}) :
    Nonempty (P.Slice s i) := by
  have hy := H.sub (P.sub s.property)
  have inj : Function.Injective (Pencil.insert (F := F) hy) :=
    fun _ _ h => Subtype.ext (congrArg (fun z : F.locus U => z.val.2) h)
  have pr (y : Y) : π (i y) = s.val := by
    have h : i y ∈ Set.range i := mem_range_self _
    rw [hr] at h
    exact h
  obtain ⟨k, hk, inc⟩ := lift_to_fibre i hi hr (j.comp (Pencil.insert hy)) (hj.comp inj)
    (fun _ => base _)
  obtain ⟨old, ho, eq, hits⟩ := slice_product P.map P.base P.inj P.hits s i hi hr
  exact ⟨hi.injective, k, old, inc, eq, hk, ho,
    cut_fibre_range hj base H.left H.right H.below H.above hy (P.sub s.property)
      i hi.injective pr k inc old hits⟩

/-- Both the cone and the smooth cylinder take the same exterior labels
to their actual endpoints. -/
theorem Slice.ends {P : H.Product π j V O} (D : P.Slice s i)
    {e : E} {f : C(I × Circle, ℂ × ℂ)}
    (m : (A e).Cylinder F s.val (u e) (v e) f) (z : Circle) :
    D.old (P.label (e, false) z) = m.place D.affine (0, z) ∧
    D.old (P.label (e, true) z) = m.place D.affine (1, z) := by
  have h := H.rim_lift j (P.sub s.property) m z
  exact ⟨D.embed ((D.eq _).trans ((P.rim _ _ _).trans (h.1.trans (D.inc _).symm))),
    D.embed ((D.eq _).trans ((P.rim _ _ _).trans (h.2.trans (D.inc _).symm)))⟩

end Product
end SectionConjecture.LogBound.PlaneAnchor.Node.Chart.Cuts
