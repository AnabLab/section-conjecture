import SectionConjecture.LogBound.TorusCharts.AuxiliaryGeneration
import Mathlib.Topology.Homotopy.Lifting

/-!
# Transport along a segment deformation

In the interpolation of trmark 163–186 the polygon and the original path
may use different clocks. Compare them on one punctured line by a homotopy
fixing both endpoints, then lift that homotopy to the marked cover.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TorusCharts.Centre

open unitInterval OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

/-- A pointwise segment deformation of a reparametrized path, in the
fibre of a subset of a product, is a homotopy relative to the endpoints. -/
private theorem homotopicRel_of_segment {T : Type*} [TopologicalSpace T]
    {S : Set (T × ℂ)} (x : T) (p q : C(I, S))
    (hp : ∀ u, (p u).val.1 = x) (hq : ∀ u, (q u).val.1 = x)
    (h₀ : q 0 = p 0) (h₁ : q 1 = p 1)
    (θ : C(I, I)) (e₀ : θ 0 = 0) (e₁ : θ 1 = 1)
    (hs : ∀ u, ∀ z ∈ segment ℝ (p (θ u)).val.2 (q u).val.2, (x, z) ∈ S) :
    q.HomotopicRel p {0, 1} := by
  let a : Path (p 0) (p 1) := ⟨p, rfl, rfl⟩
  let b : Path (p 0) (p 1) := ⟨q, h₀, h₁⟩
  let a' := a.reparam θ θ.continuous e₀ e₁
  let z (v : I × I) : ℂ :=
    (1 - (v.1 : ℝ)) • (p (θ v.2)).val.2 + (v.1 : ℝ) • (q v.2).val.2
  have hz (v : I × I) : (x, z v) ∈ S := by
    apply hs v.2
    rw [segment_eq_image]
    exact ⟨(v.1 : ℝ), v.1.property, rfl⟩
  have hzcont : Continuous z := by
    dsimp only [z]
    fun_prop
  let straight : a'.Homotopy b :=
    { toFun v := ⟨(x, z v), hz v⟩
      continuous_toFun := (continuous_const.prodMk hzcont).subtype_mk _
      map_zero_left u := Subtype.ext (Prod.ext (hp (θ u)).symm (by
        change z (0, u) = (p (θ u)).val.2
        simp [z]))
      map_one_left u := Subtype.ext (Prod.ext (hq u).symm (by
        change z (1, u) = (q u).val.2
        simp [z]))
      prop' t u hu := by
        have he : q u = p (θ u) := by
          rcases hu with hu | hu
          · rw [hu, e₀]
            exact h₀
          · rw [Set.mem_singleton_iff.mp hu, e₁]
            exact h₁
        refine Subtype.ext (Prod.ext (hp (θ u)).symm ?_)
        change z (t, u) = (p (θ u)).val.2
        simp only [z, he, ← add_smul, sub_add_cancel, one_smul] }
  exact ⟨((Path.Homotopy.reparam a θ θ.continuous e₀ e₁).trans straight).symm⟩

variable {T : Type} [TopologicalSpace T] (P : MarkedLines T)

/-- A perturbation staying on the prescribed segments keeps the endpoint
of the lifted path, including after an endpoint-preserving reparametrization. -/
theorem liftEnd_eq_of_segment {y : P.Y} {γ δ : unitInterval → ℂ}
    (h : Liftable P y γ) (hc : Continuous δ) (h0 : δ 0 = γ 0) (h1 : δ 1 = γ 1)
    (θ : C(unitInterval, unitInterval)) (e0 : θ 0 = 0) (e1 : θ 1 = 1)
    (hs : ∀ u, ∀ z ∈ segment ℝ (γ (θ u)) (δ u), (P.base y, z) ∈ P.dom) :
    Liftable P y δ ∧ liftEnd P y δ = liftEnd P y γ := by
  have hd : Liftable P y δ :=
    ⟨hc, h0.trans h.2.1, fun u ↦ hs u (δ u) (right_mem_segment ℝ _ _)⟩
  have hom : (domPath P hd).HomotopicRel (domPath P h) {0, 1} :=
    homotopicRel_of_segment (P.base y) (domPath P h) (domPath P hd) (fun _ ↦ rfl)
      (fun _ ↦ rfl) (Subtype.ext (Prod.ext rfl h0)) (Subtype.ext (Prod.ext rfl h1))
      θ e0 e1 hs
  refine ⟨hd, ?_⟩
  classical
  simpa only [liftEnd, dite_eq_left hd, dite_eq_left h, IsCoveringMap.liftPath] using
    P.cover.liftPath_apply_one_eq_of_homotopicRel hom y (domPath_zero P hd) (domPath_zero P h)

end SectionConjecture.LogBound.TorusCharts.Centre
