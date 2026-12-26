import SectionConjecture.LogBound.PlaneAnchor.RadialGluing
import SectionConjecture.LogBound.PlaneAnchor.RadialEdges
import SectionConjecture.LogBound.PlaneAnchor.SquareFamily
import SectionConjecture.LogBound.PlaneAnchor.RayUnitBound
import SectionConjecture.LogBound.PlaneAnchor.RayBox
import SectionConjecture.LogBound.PlaneAnchor.IntoProbe

/-!
# The pinching homotopy in the closed plane family

Each smooth cylinder is compared to its own central cone by a square
parametrized by its angular variable. On their common boundaries these
squares follow exactly the points of the marked exterior.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node.Chart.Cuts.Product

open Smoothing Necks Set Topology Filter
open scoped unitInterval

variable {S G E X O Y Z : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [TopologicalSpace X] [T2Space X]
    [TopologicalSpace O] [CompactSpace O] [TopologicalSpace Y] [T2Space Y] [TopologicalSpace Z]
    [TopologicalSpace E] [DiscreteTopology E] [Finite E] {F : Pencil S G} {A : E → Chart S G}
    {U K V : Set (S × G × ℂ)} {r : ℝ} {u v L : E → ℂ} {π : X → S × G × ℂ}
    {j : C(F.locus U, X)} {H : Cuts F A U K r u v} {P : H.Product π j V O}
    {i : C(Y, X)} {i₀ : C(Z, X)} {p : S} {g : G} {w : ℂ}
    (inside : ∀ t, rayParameter p g w t ∈ V)
    (base : ∀ a, π (j a) = a.val.1)

omit [T2Space X] [CompactSpace O] [TopologicalSpace E] [DiscreteTopology E] in
/-- All the moving models are contractible on a single set of short rays. -/
theorem box_control (P : H.Product π j V O) (hV : (p, g, (0 : ℂ)) ∈ interior V) :
    ∀ᶠ w in 𝓝 (0 : ℂ), ∃ hv : (∀ t, rayParameter p g w t ∈ V),
      ∀ e, ContractibleSpace (P.box hv e) := by
  filter_upwards [H.ray_control hV P.sub (fun {_} ha hn => ray_unit_bound ha hn)] with w hw
  exact ⟨hw.choose, fun e => (hw.choose_spec e).2⟩

/-- Homotopy in the total pullback to the segment from the singular time
to the chosen smooth time. -/
theorem homotopy (hj : Function.Injective j)
    (D₀ : P.Slice (ray inside 0) i₀) (D : P.Slice (ray inside 1) i)
    (c : ∀ e, (A e).Cylinder F (ray inside 0).val (u e) (v e) (cone (u e) (v e)))
    (m : ∀ e, (A e).Cylinder F (ray inside 1).val (u e) (v e) (neck (u e) (v e) (L e)))
    (hl : ∀ e, (L e).re < 0)
    (C : Pinch D₀.old D.old (assemble fun e => (c e).place D₀.affine)
      (assemble fun e => (m e).place D.affine) (placedNodes c D₀.affine) waistTime)
    (hbox : ∀ e, ContractibleSpace (P.box inside e)) :
    (D.into base (ray inside)).Homotopic ((D₀.into base (ray inside)).comp C.f) := by
  let T := {q : X × I // π q.1 = (ray inside q.2).val}
  let rev : C(I, I) := ⟨unitInterval.symm, by fun_prop⟩
  let N := fun e => (m e).place D.affine
  let b := D.into base (ray inside)
  let a := (D₀.into base (ray inside)).comp C.f
  let W := P.sweep (ray inside) rev
  have he := sweep_pinch base (ray inside) D₀ D C rev unitInterval.symm_zero unitInterval.symm_one
  have coll := D₀.collars D c m hl
  have fill (e : E) : ∃ B : C(I × I × Circle, T),
      (∀ x, B (0, x) = b (N e x)) ∧ (∀ x, B (1, x) = a (N e x)) ∧
      (∀ z o, D.old o = N e (0, z) → ∀ t, W (t, o) = B (t, 0, z)) ∧
      ∀ z o, D.old o = N e (1, z) → ∀ t, W (t, o) = B (t, 1, z) := by
    obtain ⟨f, hf, h₁, h₂, h₃⟩ := box_sides inside base hj D₀ D c m C rev e
    obtain ⟨p', q', l, r', hp, hq, hleft, hright, pl, pr, ql, qr⟩ :=
      radial_edges D.old D.old_inj (N e) (fun s z => (coll.edge (e, s, z)).mpr)
        b a W (fun o => (he o).1) (fun o => (he o).2) f hf h₁ h₂ h₃
    have := hbox e
    obtain ⟨J, b₀, b₁, bl, br⟩ := fill_square_family p' q' l r' pl pr ql qr
    refine ⟨f.comp J, ?_, ?_, ?_, ?_⟩
    · rintro ⟨s, z⟩
      exact (congrArg f (b₀ s z)).trans (hp _)
    · rintro ⟨s, z⟩
      exact (congrArg f (b₁ s z)).trans (hq _)
    · exact fun z o ho t => ((congrArg f (bl t z)).trans (hleft z o ho t)).symm
    · exact fun z o ho t => ((congrArg f (br t z)).trans (hright z o ho t)).symm
  choose B hb ha lo up using fill
  refine radial_homotopy D.old N D.old_inj coll.hn ?_
    (fun e x => (coll.edge (e, x)).mp) b a W B (fun o => (he o).1) (fun o => (he o).2)
    hb ha lo up
  intro y
  rcases coll.hy y with h | ⟨⟨e, x⟩, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨e, x, h⟩

end SectionConjecture.LogBound.PlaneAnchor.Node.Chart.Cuts.Product
