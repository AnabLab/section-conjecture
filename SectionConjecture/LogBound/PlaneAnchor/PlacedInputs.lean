import SectionConjecture.LogBound.PlaneAnchor.CylinderEnds
import SectionConjecture.LogBound.PlaneAnchor.JointCylinders

/-!
# Collars from the cuts in the two plane fibres

Place all patches of each fibre by its single affine inclusion. The exterior
is obtained by deleting just the strict patches. This gives both the cover
and the exclusion of all but the two ends of each cylinder.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor

open Set
open scoped unitInterval

namespace Node

variable {S G : Type}

/-- Delete only points of the chart patch strictly inside both radii.
The inverse-chart condition in `patch` is retained. -/
def Chart.strictPatch (A : Chart S G) (F : Pencil S G) (y : S × G × ℂ) (u v : ℂ) :
    Set (F.fibre y) :=
  {z | z.val ∈ A.patch F y u v ∧ ‖(A.uv (y, z.val)).1‖ < ‖u‖ ∧
    ‖(A.uv (y, z.val)).2‖ < ‖v‖}

/-- Disjointness can be checked on the closed patches in the affine plane. -/
theorem Chart.Cylinder.place_disjoint {A B : Chart S G} {F : Pencil S G}
    {y : S × G × ℂ} {u v u' v' : ℂ} {f g : C(I × Circle, ℂ × ℂ)}
    (m : A.Cylinder F y u v f) (n : B.Cylinder F y u' v' g)
    {X : Type} [TopologicalSpace X] (j : C(F.fibre y, X)) (hj : Function.Injective j)
    (apart : Disjoint (A.patch F y u v) (B.patch F y u' v')) :
    Disjoint (Set.range (m.place j)) (Set.range (n.place j)) := by
  rw [m.place_range, n.place_range]
  apply Set.disjoint_left.mpr
  rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, he⟩
  have eq : w = z := hj he
  subst w
  exact Set.disjoint_left.mp apart (show z.val ∈ A.patch F y u v from hz) hw

end Node

namespace Smoothing.Necks

open Node

variable {S G E O X Y : Type} [TopologicalSpace O] [TopologicalSpace X] [TopologicalSpace Y]
    {F : Pencil S G} {a b : S × G × ℂ} {A : E → Chart S G} {u v L : E → ℂ}

private theorem cut_cover {f : E → C(I × Circle, ℂ × ℂ)}
    (m : ∀ e, (A e).Cylinder F a (u e) (v e) (f e))
    (j : C(F.fibre a, X)) (old : C(O, X))
    (cut : range old = (⋃ e, j '' (A e).strictPatch F a (u e) (v e))ᶜ) :
    ∀ x, x ∈ range old ∨ ∃ e, x ∈ range ((m e).place j) := by
  intro x
  by_cases hx : x ∈ range old
  · exact Or.inl hx
  rw [cut, mem_compl_iff, not_not] at hx
  obtain ⟨e, z, hz, rfl⟩ := mem_iUnion.mp hx
  refine Or.inr ⟨e, ?_⟩
  rw [(m e).place_range]
  exact ⟨z, hz.1, rfl⟩

private theorem cut_miss (j : C(F.fibre a, X)) (old : C(O, X))
    (cut : range old = (⋃ e, j '' (A e).strictPatch F a (u e) (v e))ᶜ)
    (e : E) (z : F.fibre a) (hz : z.val ∈ (A e).patch F a (u e) (v e))
    (h₁ : ‖((A e).uv (a, z.val)).1‖ < ‖u e‖)
    (h₂ : ‖((A e).uv (a, z.val)).2‖ < ‖v e‖) : j z ∉ range old := by
  rw [cut, mem_compl_iff, not_not]
  exact mem_iUnion.mpr ⟨e, z, ⟨hz, h₁, h₂⟩, rfl⟩

variable [TopologicalSpace E] [DiscreteTopology E]

/-- The nodes are read from the given central charts. -/
def placedNodes (c : ∀ e, (A e).Cylinder F a (u e) (v e) (cone (u e) (v e)))
    (j : C(F.fibre a, X)) : C(E, X) :=
  ⟨fun e => (c e).place j (waistTime, 1), continuous_of_discreteTopology⟩

/-- Identify the node with a prescribed point of the central affine fibre. -/
theorem placedNodes_eq (c : ∀ e, (A e).Cylinder F a (u e) (v e) (cone (u e) (v e)))
    (j : C(F.fibre a, X)) (e : E) (z : F.fibre a) (hz : z.val = (A e).xy (a, 0)) :
    placedNodes c j e = j z := by
  change j ((c e).lift (waistTime, 1)) = j z
  exact congrArg j (Subtype.ext (((c e).node (s := (waistTime, 1)) rfl).trans hz.symm))

/-- Assemble the central cones and smooth necks with the same two cuts
and the same labels in the abstract exterior. -/
theorem placed_inputs
    (c : ∀ e, (A e).Cylinder F a (u e) (v e) (cone (u e) (v e)))
    (n : ∀ e, (A e).Cylinder F b (u e) (v e) (neck (u e) (v e) (L e)))
    (hu : ∀ e, u e ≠ 0) (hv : ∀ e, v e ≠ 0) (hl : ∀ e, (L e).re < 0)
    (ja : C(F.fibre a, X)) (jb : C(F.fibre b, Y))
    (ha : Function.Injective ja) (hb : Function.Injective jb)
    (da : ∀ i k, i ≠ k →
      Disjoint ((A i).patch F a (u i) (v i)) ((A k).patch F a (u k) (v k)))
    (db : ∀ i k, i ≠ k →
      Disjoint ((A i).patch F b (u i) (v i)) ((A k).patch F b (u k) (v k)))
    (old : C(O, X)) (near : C(O, Y)) (ho : Function.Injective old) (hn : Function.Injective near)
    (cutA : range old = (⋃ e, ja '' (A e).strictPatch F a (u e) (v e))ᶜ)
    (cutB : range near = (⋃ e, jb '' (A e).strictPatch F b (u e) (v e))ᶜ)
    (lower upper : E → Circle → O)
    (lo : ∀ e z,
      near (lower e z) = (n e).place jb (0, z) ∧ old (lower e z) = (c e).place ja (0, z))
    (up : ∀ e z,
      near (upper e z) = (n e).place jb (1, z) ∧ old (upper e z) = (c e).place ja (1, z)) :
    CollarInputs old near (assemble fun e => (c e).place ja) (assemble fun e => (n e).place jb)
      (placedNodes c ja) waistTime := by
  refine joint_inputs old near (fun e => (c e).place ja) (fun e => (n e).place jb)
    (placedNodes c ja) ho hn ?_ ?_ ?_ ?_ (fun _ => rfl)
    (cut_cover c ja old cutA) (cut_cover n jb near cutB) lower upper lo up ?_ ?_
  · exact fun e => (n e).place_injective jb hb.injOn (hu e) (hl e)
  · intro e r s
    exact (c e).place_pinched ja ha.injOn (hu e) (hv e)
  · exact fun i k h => (c i).place_disjoint (c k) ja ha (da i k h)
  · exact fun i k h => (n i).place_disjoint (n k) jb hb (db i k h)
  · exact fun e => (c e).place_ends ja old ((c e).central_ends (hu e) (hv e))
      (cut_miss ja old cutA e)
  · exact fun e => (n e).place_ends jb near ((n e).smooth_ends (hu e) (hv e) (hl e))
      (cut_miss jb near cutB e)

end Smoothing.Necks
end SectionConjecture.LogBound.PlaneAnchor
