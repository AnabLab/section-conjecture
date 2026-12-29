import SectionConjecture.LogBound.PlaneAnchor.FormMinor
import SectionConjecture.LogBound.PlaneAnchor.PencilMove

/-!
# Identifying the actual projective fibre with the pencil level

Use the projective point of the given plane model, without a new
marking and without discarding the line at infinity.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.PlaneAnchor.Fermat

open Metric Topology AlgebraicGeometry AlgebraicGeometry.PSpace
open OAI.NumberTheory.Transcendence Analytic PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink PlaneEquation

variable {d : ℕ} {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    (A : Plain E (Terms d))

theorem eval_pencil (d : ℕ) (a t : ℂ) (v : Fin 3 → ℂ) :
    MvPolynomial.eval v (deformation d a t) = pencil d a t v := by
  simp [deformation, pencil]

theorem mem_at_pencil {a t : ℂ} {s : A.H.Pt}
    (he : form (A.coord s) = deformation d a t)
    {y : CP (Fin 3)} {v : Fin 3 → ℂ} (hv : Rep y v) :
    y ∈ (model A.X).image (A.H.seat s) ↔ pencil d a t v = 0 := by
  rw [mem_fibre A s hv, he, eval_pencil]

theorem at_pencil {a t : ℂ} {s : A.H.Pt}
    (he : form (A.coord s) = deformation d a t) :
    ∃ j : C((universal A).pt (A.H.seat s), Pencil d a),
      (∀ x, (j x).val.2 = (model A.X).j.pt x.val) ∧ Topology.IsEmbedding j ∧
      (∀ x, time (j x) = t) ∧ ∀ y, time y = t → y ∈ Set.range j := by
  let Z := model A.X
  let point := fun x : (universal A).pt (A.H.seat s) => Z.j.pt x.val
  let g : (universal A).pt (A.H.seat s) → Pencil d a := fun x =>
    ⟨(t, point x), fun _ hv => (mem_at_pencil A he hv).mp ⟨x, rfl⟩⟩
  have hc : Continuous point := (Z.j.continuous_pt).comp continuous_subtype_val
  have hg : Continuous g := (continuous_const.prodMk hc).subtype_mk _
  refine ⟨⟨g, hg⟩, fun _ => rfl, ?_, fun _ => rfl, ?_⟩
  · let f := fun y : Pencil d a => (A.H.seat s, y.val.2)
    have hf : Continuous f := continuous_const.prodMk (continuous_snd.comp continuous_subtype_val)
    have eq : f ∘ g = (fun z : Z.X.pt ℂ => (Z.π.pt z, Z.j.pt z)) ∘ Subtype.val :=
      funext fun x => Prod.ext x.property.symm rfl
    exact Topology.IsEmbedding.of_comp (f := g) hg hf (by rw [eq]; exact Z.isEmbedding.comp .subtypeVal)
  · intro y hy
    obtain ⟨v, hv⟩ := exists_rep y.val.2
    have mem : y.val.2 ∈ Z.image (A.H.seat s) :=
      (mem_at_pencil A he hv).mpr (by rw [← hy]; exact y.property v hv)
    obtain ⟨z, eq⟩ := mem
    exact ⟨z, Subtype.ext (Prod.ext hy.symm eq)⟩

end SectionConjecture.LogBound.PlaneAnchor.Fermat
