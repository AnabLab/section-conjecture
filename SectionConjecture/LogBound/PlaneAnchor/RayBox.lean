import SectionConjecture.LogBound.PlaneAnchor.ModelSides
import SectionConjecture.LogBound.PlaneAnchor.RayControl

/-!
# One box for each marked cylinder

Use the actual unit on the segment. Both ends of the homotopy and
both seams belong to this same model, with the cone read by the pinch.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node.Chart.Cuts.Product

open Smoothing.Necks Set Topology
open scoped unitInterval

variable {S G E X O Y Z : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [TopologicalSpace X] [T2Space X]
    [TopologicalSpace O] [TopologicalSpace Y] [TopologicalSpace Z]
    [TopologicalSpace E] [DiscreteTopology E] {F : Pencil S G} {A : E → Chart S G}
    {U K V : Set (S × G × ℂ)} {r : ℝ} {u v L : E → ℂ} {π : X → S × G × ℂ}
    {j : C(F.locus U, X)} {H : Cuts F A U K r u v} {P : H.Product π j V O}
    {i : C(Y, X)} {i₀ : C(Z, X)} {p : S} {g : G} {w : ℂ}
    (inside : ∀ t, rayParameter p g w t ∈ V)
    (base : ∀ a, π (j a) = a.val.1)

/-- Model for the continuous filling, keeping the time of every point. -/
def box (P : H.Product π j V O) (e : E) :=
  radialUnit w 1 ‖u e‖ ‖v e‖ (H.rayUnit e (fun t => P.sub (inside t)))

/-- One box for the four sides, with the angular coordinate retained
along both boundary tracks. -/
theorem box_sides (hj : Function.Injective j)
    (D₀ : P.Slice (ray inside 0) i₀) (D : P.Slice (ray inside 1) i)
    (c : ∀ e, (A e).Cylinder F (ray inside 0).val (u e) (v e) (cone (u e) (v e)))
    (m : ∀ e, (A e).Cylinder F (ray inside 1).val (u e) (v e) (neck (u e) (v e) (L e)))
    (C : Pinch D₀.old D.old (assemble fun e => (c e).place D₀.affine)
      (assemble fun e => (m e).place D.affine) (placedNodes c D₀.affine) waistTime)
    (rev : C(I, I)) (e : E) :
    let N := (m e).place D.affine
    ∃ f : C(P.box inside e, {q : X × I // π q.1 = (ray inside q.2).val}), IsEmbedding f ∧
      (∀ x, D.into base (ray inside) (N x) ∈ range f) ∧
      (∀ x, ((D₀.into base (ray inside)).comp C.f) (N x) ∈ range f) ∧
      ∀ s z o, s = 0 ∨ s = 1 → D.old o = N (s, z) →
        ∀ t, P.sweep (ray inside) rev (t, o) ∈ range f := by
  have k := fun t => P.sub (inside t)
  have hh := H.rayUnit_apply e k
  refine ⟨H.modelMap e k hh base, H.modelMap_isEmbedding e k hh base hj,
    D.in_model inside hh base (m e), ?_, D.seam_in_model inside hh base (m e) rev⟩
  intro x
  change D₀.into base _ (C.f ((assemble fun l => (m l).place D.affine) (e, x))) ∈ _
  rw [C.inside]
  exact D₀.in_model inside hh base (c e) x

end SectionConjecture.LogBound.PlaneAnchor.Node.Chart.Cuts.Product
